"""Prompt builders for PS5 (BagRel) agent."""

import json
import textwrap

BLOCKLIST = """\
IMPORTANT — DO NOT:
- Reproduce any operator already in the pbt-core BAG_REGISTRY (listed below)
- Set supports_listing=False — BagRel requires row-level collect()
- Use operators where collect() is impractical (crossJoin, very large outputs)
- Use non-deterministic ops (sample, shuffle) without a fixed seed
- Use F.lit(...).cast(...) or column casts
"""

TEMPLATE_CONTEXT = """\
# OperatorSpec — base class (do NOT redefine)

from typing import List
from error.Error import GenerationError

class OperatorSpec:
    op_name:          str  = ""
    min_version:      str  = "2.0"
    is_binary:        bool = False
    supports_listing: bool = True    # MUST be True for BagRel

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        return self

    def emit_listing_check(self, sink: str, indented: List[str], q2_expr="") -> List[str]:
        # Return lines asserting a BAG (row-level) relation.
        # Pattern: _run_q() returns collected rows of input
        #          _run_r() returns collected rows of output
        # Use helpers: compare_subset_collected, compare_collected from pbt.util
        # NOTE: compare_equal_collected does NOT exist — use compare_collected instead.
        # IMPORTANT: Never import or reference F (pyspark.sql.functions) inside this
        #   method body — F is already available globally.  Importing F inside a function
        #   causes Python to treat F as a local variable for the entire function scope,
        #   breaking all F references before the import line.
        # IMPORTANT: Never reference {sink} at the top level of the returned list.
        #   Only use {sink} inside _run_q() / _run_r() closures.  Top-level lines execute
        #   before indented setup code, so {sink} (e.g. Node_0) is not yet defined.
        # IMPORTANT: Only use decide_parameters() with column-type constraints when the
        #   operator genuinely requires a specific column type (e.g. avg/sum need numeric,
        #   explode needs array, filter needs bool).  For operators that work on any schema
        #   (drop, sort, withColumnRenamed, cache, alias, etc.) do NOT add any column-type
        #   requirement in decide_parameters — leave it as the default no-op.  Adding
        #   unnecessary GenerationError raises for generic operators causes batch generation
        #   to fail because no random schema satisfies an artificially strict constraint.
        # IMPORTANT: VALID required_types values are ONLY: 'int', 'float', 'double', 'string', 'bool'.
        #   For numeric operators use required_types=['int', 'float', 'double'].
        #   NEVER use 'numeric' or 'number' — those strings are not recognized by the framework.
        raise NotImplementedError


# ── EXAMPLE 1: filter — result rows are a subset of input rows ───────────────

class FilterSpec(OperatorSpec):
    op_name = "filter"

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        cols = ctx.get_all_referencable_columns([sink_name], required_types=['bool'])
        if not cols:
            raise GenerationError("FilterSpec: no bool column available")
        self._pred = f"F.col('{sample_from(cols).name}')"
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_pred = {self._pred}",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "def _run_r():",
            *indented,
            f"    return {sink}.filter(_pred).collect()",
            "from pbt.util import compare_subset_collected",
            "_q, _r = _run_q(), _run_r()",
            "assert len(_r) <= len(_q), f'filter bag: {len(_r)} > {len(_q)}'",
            "_ok, _msg = compare_subset_collected(_r, _q)",
            "assert _ok, f'filter bag violated: {_msg}'",
        ]


# ── EXAMPLE 2: distinct — result rows are a subset and are unique ─────────────

class DistinctSpec(OperatorSpec):
    op_name = "distinct"

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "def _run_r():",
            *indented,
            f"    return {sink}.distinct().collect()",
            "from pbt.util import compare_subset_collected",
            "_q, _r = _run_q(), _run_r()",
            "_ok, _msg = compare_subset_collected(_r, _q)",
            "assert _ok, f'distinct bag violated: {_msg}'",
            "assert len(_r) == len(set(tuple(row) for row in _r)), 'distinct: duplicates in result'",
        ]
"""

def build_spec_prompt(catalog: list[dict], lessons_text: str, attempted: list[str]) -> str:
    catalog_names = [e["name"] for e in catalog]
    tried_counts: dict[str, int] = {}
    for e in catalog:
        op = e.get("op_name", "")
        if op:
            tried_counts[op] = tried_counts.get(op, 0) + 1
    tried_summary = ", ".join(f"{op}(×{n})" for op, n in sorted(tried_counts.items())) or "none yet"

    return textwrap.dedent(f"""\
        You are a research engineer specialising in PySpark DataFrame operator semantics.

        Your task: propose ONE new BagRel property — a row-level (bag/multiset) relation
        between a PySpark operator's input rows and output rows.

        ## What is BagRel?
        For an operator op, assert: BagRel_op( input_rows, output_rows )
        Relations include:
          - subset:    output rows ⊆ input rows  (e.g. filter, distinct, leftSemi)
          - superset:  output rows ⊇ input rows  (e.g. withColumn — same rows, extra column)
          - equal:     output rows == input rows  (as multisets, e.g. orderBy, repartition)
          - union:     output = q1 rows ∪ q2 rows (e.g. union, leftOuter)
          - other well-defined bag relation

        ## Already in catalog — do NOT duplicate
        {json.dumps(catalog_names, indent=2) if catalog_names else '[]'}

        ## Names already attempted
        {', '.join(attempted) if attempted else 'None yet.'}

        ## Operators already tried
        {tried_summary}

        ## Past failure lessons
        {lessons_text}

        {BLOCKLIST}

        ## Your task
        Propose ONE new OperatorSpec for a PySpark operator NOT in the registry.
        Interesting candidates: filter, distinct, withColumn, union, orderBy,
        leftSemi, leftOuter, leftAnti, innerJoin, rightOuter,
        dropDuplicates, select, withColumnRenamed, drop, coalesce, repartition,
        where, alias, sort, explode, etc.

        The bag relation must be:
        - Deterministic and row-verifiable via collect()
        - Non-trivial (not already implied by existing property)
        - supports_listing MUST be True

        Output the property CARD in this exact format:

        # <ClassName>

        **statement**: <one sentence: what bag relation (subset | superset | equal | union | other) holds between input and output rows of the operator>

        **notes**: <PySpark operator name; how rows are compared; any column renaming; null handling; "Requires Spark >= <min_version>">

        Then output ONE ```json ... ``` block:
        {{
          "name": "<ClassName>",
          "op_name": "<operator_name>",
          "is_binary": false,
          "supports_listing": true,
          "min_version": "2.0",
          "rationale": "<one sentence>"
        }}
    """)


def build_instantiate_prompt(spec_json: dict) -> str:
    return textwrap.dedent(f"""\
        Based on the property spec above, implement the OperatorSpec subclass.

        ## Template
        ```python
        {TEMPLATE_CONTEXT}
        ```

        ## Target property
        {json.dumps(spec_json, indent=2)}

        ## Rules
        1. Output ONLY the class definition — no imports, no extra code.
        2. Class name must be exactly: {spec_json.get('name', 'MySpec')}
        3. op_name          = "{spec_json.get('op_name', '')}"
        4. is_binary        = {spec_json.get('is_binary', False)}
        5. supports_listing = True   (required for BagRel)
        6. min_version      = "{spec_json.get('min_version', '2.0')}"
        7. Only implement emit_listing_check — do NOT implement emit_count_check.
        8. Use compare_subset_collected or compare_collected from pbt.util as needed.
           compare_equal_collected does NOT exist — use compare_collected instead.
        9. Pattern: _run_q() collects input rows, _run_r() collects output rows, then assert.
        10. Never import F (pyspark.sql.functions) inside emit_listing_check or any helper
            function it defines — F is already in global scope in the test harness.
        11. Never reference the sink variable (e.g. Node_0) at the top level of the returned
            list — only inside _run_q() / _run_r() closures.
        12. Only add column-type constraints in decide_parameters() when the operator
            genuinely requires a specific type.  For generic operators (drop, sort, alias,
            cache, withColumnRenamed, withColumns, etc.) leave decide_parameters() as the
            default no-op — never raise GenerationError for operators that accept any schema.
        13. VALID required_types strings: 'int', 'float', 'double', 'string', 'bool' — ONLY these five.
            For numeric operators (avg, sum, stddev_pop, var_samp, sqrt, ceil, floor, etc.) use
            required_types=['int', 'float', 'double'].  NEVER use required_types=['numeric'] or
            required_types=['number'] — those are not recognized and will always return empty,
            causing batch generation to fail with 0/20.
        {BLOCKLIST}

        Output EXACTLY one ```python ... ``` block. Nothing else.
    """)


def build_failure_analysis_prompt(class_code: str, failures: list[dict]) -> str:
    failure_text = "\n\n".join(
        f"--- test_{f['index']} ---\n{f['traceback']}" for f in failures
    )
    return textwrap.dedent(f"""\
        The following OperatorSpec subclass (BagRel) was tested and FAILED.

        ## Generated class
        ```python
        {class_code}
        ```

        ## Test failures
        {failure_text}

        ## Task
        Identify root cause (max 6 bullets) and classify:
        - "general"       — wrong emit_listing_check structure, wrong variable names
        - "expr_specific" — specific to this operator's bag semantics

        Output EXACTLY one ```json ... ``` block:
        {{
          "scope": "general" | "expr_specific",
          "failure_summary": "- bullet 1\\n- bullet 2\\n..."
        }}
    """)
