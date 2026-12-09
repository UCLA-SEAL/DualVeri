"""Prompt builders for PS4 (Agg Decomp) agent."""

import json
import textwrap

# ---------------------------------------------------------------------------
# Lean-unsafe blocklist
# ---------------------------------------------------------------------------

LEAN_UNSAFE_BLOCKLIST = """\
IMPORTANT — DO NOT use any of the following; they cannot be modelled in Lean:
- Integer wrap/overflow ops: int_add_wrap_*, int_subtract_wrap_*, int_multiply_wrap_*
- Cast operations: F.lit(...).cast(...) or col.cast(DataType)
- Float/double columns in sort() or orderBy() — NaN ordering is non-deterministic
- Non-deterministic ops: sample(), limit()
- Multi-column composite definitions that reconstruct an aggregation from scratch
  (e.g. manually deriving correlation from raw columns) — must use agg_fn + recombine_fn
"""

# ---------------------------------------------------------------------------
# Template context shown to the agent for Phase 2 (Instantiate)
# ---------------------------------------------------------------------------

TEMPLATE_CONTEXT = """\
# AggProperty — agent-friendly base (lives in pbt-core, do NOT redefine)

class AggProperty(ABC):
    # SLOT 1 — min PySpark version: e.g. "1.0", "3.0", "3.4"
    min_version : str = "2.0"

    # SLOT 2 — allowed column types for each role
    key_types   : List[str] = ['int', 'bool', 'string']
    val_types   : List[str] = ['int', 'float', 'double']
    val2_types  : List[str] = []     # empty = single-column agg; set for two-column aggs

    # SLOT 3 — relation between global result and local+recombine result
    # One of: "equal" | "leq" | "geq" | "bounded" | "custom"
    relation    : str = "equal"

    # SLOT 4 — tolerances (used by emit_check when relation="equal")
    epsilon_abs : float = 1e-6
    epsilon_rel : float = 1e-6

    def emit_global(self, sink: str, key: str, val: str, val2=None) -> str:
        raise NotImplementedError
        # sink is a PySpark DataFrame variable name (string).
        # key/val/val2 are column-reference strings like "F.col('amount')".
        # Return: a Python expression that produces a scalar by aggregating the
        # whole table in one pass. Example:
        #   return f"{sink}.agg(F.max({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink: str, key: str, val: str, val2=None) -> str:
        raise NotImplementedError
        # Return: a Python expression that groups by key, aggregates per group,
        # then recombines. Must produce the same scalar as emit_global for the
        # "equal" relation (or satisfy the stated inequality/bound).
        # For relation="bounded": return a (lower, upper) tuple, e.g.:
        #   f"tuple({sink}.groupBy([{key}]).agg(...).collect()[0])"

    # emit_check is auto-generated from relation; override ONLY for relation="custom"


# ── EXAMPLE 1: Max — equal relation ──────────────────────────────────────────

class MaxProperty(AggProperty):
    min_version = "1.0"
    val_types   = ['int', 'float', 'double']
    relation    = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.max({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.max({val}).alias('_m'))"
            f".agg(F.max(F.col('_m')).alias('_r'))"
            f".collect()[0]._r"
        )


# ── EXAMPLE 2: Mean — bounded relation ───────────────────────────────────────

class MeanProperty(AggProperty):
    min_version = "1.0"
    val_types   = ['int', 'float', 'double']
    relation    = "bounded"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.mean({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        # returns (min_of_means, max_of_means) — the check verifies lo <= global <= hi
        return (
            f"tuple({sink}.groupBy([{key}])"
            f".agg(F.mean({val}).alias('_m'))"
            f".agg(F.min(F.col('_m')).alias('_l'), F.max(F.col('_m')).alias('_r'))"
            f".collect()[0])"
        )


# ── EXAMPLE 3: BitXor — equal, int only, PySpark 3.0+ ─────────────────────

class BitXorProperty(AggProperty):
    min_version = "3.0"
    val_types   = ['int']
    relation    = "equal"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.bit_xor({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.bit_xor({val}).alias('_m'))"
            f".agg(F.bit_xor(F.col('_m')).alias('_r'))"
            f".collect()[0]._r"
        )
"""

# Existing ops already in pbt-core _REGISTRY
EXISTING_REGISTRY_OPS = [
    "max", "min", "sum", "count", "mean",
    "bit_xor", "bit_and", "bit_or",
    "bool_and", "bool_or",
    "collect_list", "collect_set",
]

# Aggregator functions available in step1 catalog (44 total)
AGGREGATORS = [
    "any_value", "avg", "bit_and", "bit_or", "bit_xor", "bool_and", "bool_or",
    "collect_list", "collect_set", "corr", "count", "count_distinct", "count_if",
    "covar_pop", "covar_samp", "first", "kurtosis", "last", "max", "max_by",
    "median", "min", "min_by", "mode", "percentile_approx", "product",
    "regr_avgx", "regr_avgy", "regr_count", "regr_intercept", "regr_r2",
    "regr_slope", "regr_sxx", "regr_sxy", "regr_syy", "skewness",
    "stddev_pop", "stddev_samp", "sum", "sum_distinct", "try_avg", "try_sum",
    "var_pop", "var_samp",
]

# Recombine functions available in step1 catalog (8 total)
RECOMBINES = [
    "array_compact", "array_distinct", "array_max", "array_min",
    "array_size", "flatten", "shuffle", "sort_array",
]


# ---------------------------------------------------------------------------
# Prompt builders
# ---------------------------------------------------------------------------

def build_spec_prompt(
    catalog: list[dict],
    lessons_text: str,
) -> str:
    catalog_names = [e["name"] for e in catalog]

    # Track which aggregators have been tried and how many times
    tried_counts: dict[str, int] = {}
    for e in catalog:
        agg = e.get("aggregator", "")
        if agg:
            tried_counts[agg] = tried_counts.get(agg, 0) + 1

    # Split into never-tried vs tried
    never_tried = [a for a in AGGREGATORS if a not in tried_counts
                   and a not in EXISTING_REGISTRY_OPS]
    tried_summary = ", ".join(
        f"{agg}(×{n})" for agg, n in sorted(tried_counts.items())
    ) if tried_counts else "none yet"

    return textwrap.dedent(f"""\
        You are a research engineer specialising in PySpark aggregation semantics.

        Your task: propose ONE new Aggregation Decomposability property and write a test plan for it.

        ## Lean-unsafe ops — DO NOT USE
        {LEAN_UNSAFE_BLOCKLIST}

        ## Available recombine functions
        {json.dumps(RECOMBINES, indent=2)}

        ## Already in pbt-core _REGISTRY — do NOT reproduce
        {', '.join(EXISTING_REGISTRY_OPS)}

        ## Aggregators already attempted (count = times tried including failures)
        {tried_summary}

        ## *** UNTRIED aggregators — STRONGLY PREFER one of these ***
        {json.dumps(never_tried, indent=2) if never_tried else '(all tried at least once)'}

        ## Already in catalog — do NOT duplicate
        {json.dumps(catalog_names, indent=2) if catalog_names else '[]'}

        ## Past failure lessons
        {lessons_text}

        ## Your task
        Pick ONE new aggregation decomposability property.
        RULE: you MUST pick from the UNTRIED list above unless it is empty.
        If the untried list is empty, pick an aggregator tried fewer than 2 times.
        - Follows the triplet structure: global_result = recombine(groupBy(key).agg(fn(val)))
        - Has a well-defined relation: "equal" | "leq" | "geq" | "bounded" | "custom"
        - For "custom" relation: override emit_check(); well-defined membership relations are OK
        - Prefer val_types=['int'] and relation="equal" for Lean-safe properties
        - BANNED: multi-column composite definitions that reconstruct agg from scratch

        Dominance rule: if (aggregator, "equal") is already accepted, do NOT propose
        (aggregator, "leq") or (aggregator, "geq") — it is dominated.

        Output the property CARD in this exact format:

        # <ClassName>

        **statement**: <one sentence: what must hold for all inputs, and why it is non-trivial>

        **notes**: <how null / NaN / inf are handled; what epsilon_abs/epsilon_rel to use; any known edge cases>

        Then output ONE ```json ... ``` block:
        {{
          "name": "<ClassName>",
          "aggregator": "<aggregator_name>",
          "recombine": "<recombine_fn_or_description>",
          "relation": "equal",
          "key_types": ["int", "bool", "string"],
          "val_types": ["int"],
          "val2_types": [],
          "epsilon_abs": 1e-6,
          "epsilon_rel": 1e-6,
          "min_version": "1.0",
          "rationale": "<one sentence why this property is interesting>"
        }}
    """)


def build_instantiate_prompt(spec_json: dict) -> str:
    return textwrap.dedent(f"""\
        Based on the property spec above, implement the AggProperty subclass.

        ## Template
        ```python
        {TEMPLATE_CONTEXT}
        ```

        ## Target property
        {json.dumps(spec_json, indent=2)}

        ## Rules
        1. Output ONLY the class definition — no imports, no extra code, no usage example.
        2. Class name must be exactly: {spec_json.get('name', 'MyProp')}
        3. min_version = "{spec_json.get('min_version', '1.0')}"
        4. val_types   = {spec_json.get('val_types', ['int'])}
        5. val2_types  = {spec_json.get('val2_types', [])}
        6. relation    = "{spec_json.get('relation', 'equal')}"
        7. epsilon_abs = {spec_json.get('epsilon_abs', 1e-6)}
        8. epsilon_rel = {spec_json.get('epsilon_rel', 1e-6)}
        9. emit_global must aggregate the WHOLE table in one pass.
        10. emit_local_recombine must groupBy(key) → agg → recombine → scalar.
        11. For relation="bounded": return a (lower, upper) tuple from emit_local_recombine.
        12. For relation="custom": also implement emit_check(q_global, q_local) -> List[str].
        {LEAN_UNSAFE_BLOCKLIST}

        Output EXACTLY one ```python ... ``` block. Nothing else.
    """)


def build_failure_analysis_prompt(class_code: str, failures: list[dict]) -> str:
    failure_text = "\n\n".join(
        f"--- test_{f['index']} ---\n{f['traceback']}" for f in failures
    )
    return textwrap.dedent(f"""\
        The following AggProperty subclass was tested and FAILED.

        ## Generated class
        ```python
        {class_code}
        ```

        ## Test failures
        {failure_text}

        ## Task
        1. Identify the root cause (max 6 bullets).
        2. Classify scope:
           - "general"       — affects any AggProperty (wrong emit structure, null guard, etc.)
           - "expr_specific" — specific to this aggregation's semantics

        Output EXACTLY one ```json ... ``` block:
        {{
          "scope": "general" | "expr_specific",
          "failure_summary": "- bullet 1\\n- bullet 2\\n..."
        }}
    """)
