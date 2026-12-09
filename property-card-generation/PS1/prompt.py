"""Prompt builders for PS1 (HOE Rewrite) agent."""

import json
import textwrap

BLOCKLIST = """\
IMPORTANT — DO NOT use any of the following:
- Integer wrap/overflow ops: int_add_wrap_*, int_subtract_wrap_*
- Non-deterministic ops: sample(), limit(), shuffle()
- Float/double array elements — NaN equality is undefined in HOE predicates
- F.aggregate with merge_func that is non-associative (e.g. subtraction)
- Functions not in pyspark.sql.functions: there is no F.scan, F.zip, etc.
- Reproducing any pair already in the pbt-core PAIR_REGISTRY (listed below)
"""

TEMPLATE_CONTEXT = """\
# HOEPair — agent-friendly base (lives in pbt-core, do NOT redefine)
# All expressions operate on a shared INTEGER array column: ARR = F.col('_arr')

ARR = "F.col('_arr')"   # use this constant in your emit_lhs / emit_rhs

class HOEPair:
    min_version : str = "3.1"   # SLOT 1 — min PySpark version
    result_kind : str = "bool"  # SLOT 2 — 'bool' | 'int' | 'array'

    def decide_parameters(self) -> 'HOEPair':
        # OPTIONAL: sample random constants here, e.g. self._n = sample_int(-3, 3)
        # Must return self.
        return self

    def emit_lhs(self) -> str:
        raise NotImplementedError   # return a PySpark Column expression string

    def emit_rhs(self) -> str:
        raise NotImplementedError   # return a PySpark Column expression string


# ── EXAMPLE 1: exists ≡ size(filter) > 0  (result_kind='bool') ───────────────

class ExistsVsFilterSizePair(HOEPair):
    result_kind = 'bool'

    def decide_parameters(self):
        self._n = sample_int(-3, 3)
        return self

    def emit_lhs(self):
        return f"F.exists({ARR}, lambda _x: _x > F.lit({self._n}))"

    def emit_rhs(self):
        return f"(F.size(F.filter({ARR}, lambda _x: _x > F.lit({self._n}))) > F.lit(0))"


# ── EXAMPLE 2: transform composition  (result_kind='array') ──────────────────

class TransformCompositionPair(HOEPair):
    result_kind = 'array'

    def decide_parameters(self):
        self._a = sample_int(1, 4)
        self._b = sample_int(2, 3)
        return self

    def emit_lhs(self):
        a, b = self._a, self._b
        return (
            f"F.transform(F.transform({ARR}, lambda _x: _x + F.lit({a})), "
            f"lambda _x: _x * F.lit({b}))"
        )

    def emit_rhs(self):
        a, b = self._a, self._b
        return f"F.transform({ARR}, lambda _x: (_x + F.lit({a})) * F.lit({b}))"


# ── EXAMPLE 3: size(transform) ≡ size  (result_kind='int') ───────────────────

class SizeTransformPair(HOEPair):
    result_kind = 'int'

    def decide_parameters(self):
        self._a = sample_int(1, 5)
        return self

    def emit_lhs(self):
        return f"F.size(F.transform({ARR}, lambda _x: _x + F.lit({self._a})))"

    def emit_rhs(self):
        return f"F.size({ARR})"
"""

EXISTING_PAIRS = [
    "ExistsVsFilterSize", "ForallVsFilterSize", "ForallVsExists",
    "FilterComposition", "TransformComposition", "SizeTransform",
    "ExistsTransform", "ArrayContainsVsExists", "ForallAndComposition",
    "ExistsOrComposition", "IdentityTransform",
]

HOE_FUNCTIONS = [
    "exists", "forall", "filter", "transform", "aggregate", "zip_with",
    "array_contains", "array_distinct", "array_sort", "array_min", "array_max",
    "reverse", "size", "flatten", "array_position", "array_remove",
    "array_union", "array_intersect", "array_except", "array_repeat",
    "array_zip", "arrays_zip",
]


def build_spec_prompt(catalog: list[dict], lessons_text: str, attempted: list[str]) -> str:
    catalog_names = [e["name"] for e in catalog]
    return textwrap.dedent(f"""\
        You are a research engineer specialising in PySpark higher-order expression (HOE) semantics.

        Your task: propose ONE new HOERewrite equivalence pair and write a test plan for it.

        ## What is a HOEPair?
        A HOEPair proves that two PySpark expressions are equivalent on any integer array column.
        Both lhs and rhs operate on ARR = F.col('_arr') — a column of type Array<Integer>.
        result_kind determines how equality is checked:
          'bool'  — lhs == rhs as boolean columns
          'int'   — lhs == rhs as integer columns
          'array' — lhs and rhs produce the same array (order-sensitive)

        ## Available HOE functions (operate on arrays)
        {json.dumps(HOE_FUNCTIONS, indent=2)}

        ## Already in pbt-core PAIR_REGISTRY — do NOT reproduce
        {', '.join(EXISTING_PAIRS)}

        ## Already in catalog — do NOT duplicate
        {json.dumps(catalog_names, indent=2) if catalog_names else '[]'}

        ## Names already attempted (even if rejected)
        {', '.join(attempted) if attempted else 'None yet.'}

        ## Past failure lessons
        {lessons_text}

        {BLOCKLIST}

        ## Your task
        Propose ONE new HOEPair that:
        - Is semantically equivalent for all integer arrays (including empty, with nulls, with negatives)
        - Uses HOE functions (exists, forall, filter, transform, aggregate, zip_with, etc.)
        - Is NOT already in the registry or catalog
        - Has a non-trivial equivalence (not just x == x)
        - Prefer result_kind='bool' or 'int' over 'array' (easier to check equality)

        Output the property CARD in this exact format:

        # <ClassName>

        **statement**: <one sentence: what the LHS↔RHS equivalence asserts and why it holds>

        **notes**: <edge cases — empty array / null elements / negatives / null array — how equality (result_kind bool|int|array) is checked, plus "Requires Spark >= <min_version>">

        Then output ONE ```json ... ``` block:
        {{
          "name": "<ClassName>",
          "result_kind": "bool",
          "min_version": "3.1",
          "rationale": "<one sentence>"
        }}
    """)


def build_instantiate_prompt(spec_json: dict) -> str:
    return textwrap.dedent(f"""\
        Based on the property spec above, implement the HOEPair subclass.

        ## Template
        ```python
        {TEMPLATE_CONTEXT}
        ```

        ## Target property
        {json.dumps(spec_json, indent=2)}

        ## Rules
        1. Output ONLY the class definition — no imports, no extra code.
        2. Class name must be exactly: {spec_json.get('name', 'MyPair')}
        3. result_kind = "{spec_json.get('result_kind', 'bool')}"
        4. min_version = "{spec_json.get('min_version', '3.1')}"
        5. Use ARR = "F.col('_arr')" as the array column reference.
        6. If you need random constants, sample them in decide_parameters() using
           sample_int(lo, hi) — do NOT import anything.
        7. emit_lhs and emit_rhs must return a string that is a valid PySpark
           Column expression. Do NOT return Python-evaluated results.
        8. For result_kind='array': the comparison is order-sensitive.
        {BLOCKLIST}

        Output EXACTLY one ```python ... ``` block. Nothing else.
    """)


def build_failure_analysis_prompt(class_code: str, failures: list[dict]) -> str:
    failure_text = "\n\n".join(
        f"--- test_{f['index']} ---\n{f['traceback']}" for f in failures
    )
    return textwrap.dedent(f"""\
        The following HOEPair subclass was tested and FAILED.

        ## Generated class
        ```python
        {class_code}
        ```

        ## Test failures
        {failure_text}

        ## Task
        1. Identify the root cause (max 6 bullets).
        2. Classify scope:
           - "general"       — affects any HOEPair (wrong ARR usage, missing null guard, etc.)
           - "expr_specific" — specific to this equivalence's semantics

        Output EXACTLY one ```json ... ``` block:
        {{
          "scope": "general" | "expr_specific",
          "failure_summary": "- bullet 1\\n- bullet 2\\n..."
        }}
    """)
