"""Prompt builders for PS2 (UDF Rewrite) agent."""

import json
import textwrap

# ---------------------------------------------------------------------------
# Lean-unsafe blocklist (injected into every system prompt)
# ---------------------------------------------------------------------------

LEAN_UNSAFE_BLOCKLIST = """\
IMPORTANT — DO NOT use any of the following:
- Integer wrap/overflow ops: int_add_wrap_*, int_subtract_wrap_*, int_multiply_wrap_*
- Cast operations: F.lit(...).cast(...) or col.cast(DataType)
- Float/double columns in sort() or orderBy() — NaN ordering is non-deterministic
- Non-deterministic ops: sample(), limit()
- PySpark functions that do NOT exist: F.bitwise_and, F.bitwise_or, F.bitwise_xor,
  F.zfill, F.swapcase, F.space (use F.repeat(' ', n)), F.gcd (use F.expr('gcd(a,b)'))
- null semantics: F.least/F.greatest return the non-null side when one arg is null;
  your UDF must match this: "lambda x, y: y if x is None else (x if y is None else ...)"
- F.pow returns a double; if you need int output, use F.floor(F.pow(...)).cast('int')
  or just use col * col for squaring
"""

# ---------------------------------------------------------------------------
# Template context shown to the agent for Phase 2 (Instantiate)
# ---------------------------------------------------------------------------

TEMPLATE_CONTEXT = """\
# SimplePairedExpr — agent-friendly adapter (lives in pbt-core, do NOT redefine)

class SimplePairedExpr(PairedExpr):
    col_types   : list = ["int"]  # SLOT 1 — one entry per input column
                                  #   supported: 'int' | 'float' | 'double' | 'string' | 'date'
    is_bool     : bool = False    # SLOT 2 — True if result is boolean (filter-compatible)
    output_type : str  = ""       # SLOT 3 — "" = same as col_types[0]
                                  #   set when output differs, e.g. "int" for string→int
                                  #   MUST be a plain identifier: 'int'|'long'|'float'|'double'|'string'|'date'
                                  #   Do NOT write "IntegerType()" or "DateType()" here.

    def decide_constants(self):
        pass   # OPTIONAL: sample constants, e.g. self._n = sample_int(1, 5)

    def emit_pyspark_str(self, *cols: str) -> str:
        raise NotImplementedError
        # Each col is a string like "F.col('amount')".
        # Return the native PySpark expression as a string, e.g.:
        #   return f"F.abs({cols[0]})"

    def emit_udf_str(self, *cols: str) -> str:
        raise NotImplementedError
        # Return: F.udf(lambda ..., ReturnType())(*cols)
        # e.g.: return f"F.udf(lambda x: abs(x) if x is not None else None, IntegerType())({cols[0]})"


# ── EXAMPLE 1: single int column → int result ─────────────────────────────

class IntAbsSimple(SimplePairedExpr):
    col_types = ["int"]
    is_bool   = False

    def emit_pyspark_str(self, *cols):
        return f"F.abs({cols[0]})"

    def emit_udf_str(self, *cols):
        return f"F.udf(lambda x: abs(x) if x is not None else None, IntegerType())({cols[0]})"


# ── EXAMPLE 2: single string column → bool result ─────────────────────────

class StringIsBlankSimple(SimplePairedExpr):
    col_types = ["string"]
    is_bool   = True

    def emit_pyspark_str(self, *cols):
        return f"({cols[0]}.isNull() | (F.trim({cols[0]}) == F.lit('')))"

    def emit_udf_str(self, *cols):
        return f"F.udf(lambda x: x is None or x.strip() == '', BooleanType())({cols[0]})"


# ── EXAMPLE 3: two int columns → int result ───────────────────────────────

class IntGreatestSimple(SimplePairedExpr):
    col_types = ["int", "int"]

    def emit_pyspark_str(self, *cols):
        return f"F.greatest({cols[0]}, {cols[1]})"

    def emit_udf_str(self, *cols):
        return (
            f"F.udf(lambda x, y: x if y is None else (y if x is None else max(x, y)),"
            f" IntegerType())({cols[0]}, {cols[1]})"
        )


# ── EXAMPLE 4: single date column → int result ────────────────────────────
# Date UDF notes:
#   - PySpark passes date columns to UDFs as datetime.date objects (NOT strings).
#   - Always guard: if x is None: return None
#   - Use DateType() as the return type for date→date UDFs.
#   - For date→int UDFs use IntegerType().

class DateDayOfWeekSimple(SimplePairedExpr):
    col_types   = ["date"]
    is_bool     = False
    output_type = "int"

    def emit_pyspark_str(self, *cols):
        # F.dayofweek returns 1=Sunday … 7=Saturday
        return f"F.dayofweek({cols[0]})"

    def emit_udf_str(self, *cols):
        # datetime.date.isoweekday() returns 1=Monday … 7=Sunday → shift to match Spark
        return (
            f"F.udf(lambda x: None if x is None else (x.isoweekday() % 7) + 1,"
            f" IntegerType())({cols[0]})"
        )
"""

# Existing ops from pbt-core that the agent should NOT reproduce
EXISTING_OPS = [
    "NumericGreaterThan", "Between", "StartsWith", "Contains", "Membership",
    "EndsWith", "NumericAbs", "StringUpper", "StringLength", "Substr",
    "Coalesce", "Strip", "SubstringIndex", "StripLower", "StringLower",
    "NumericNegate", "NumericFloor", "NumericMod", "StringReverseUDF",
]


# ---------------------------------------------------------------------------
# Prompt builders
# ---------------------------------------------------------------------------

def build_spec_prompt(
    catalog: list[dict],
    lessons_text: str,
) -> str:
    catalog_names = [e["name"] for e in catalog]
    catalog_mechanisms = [
        f"{e['name']}: {e['builtin_call']}"
        for e in catalog
        if e.get("status") == "accepted"
        and e.get("builtin_call", "").startswith("<") is False
    ]
    return textwrap.dedent(f"""\
        You are a research engineer specialising in PySpark semantics.

        Your task: propose ONE new UDF Rewrite property and write a test plan for it.

        ## Lean-unsafe ops — DO NOT USE
        {LEAN_UNSAFE_BLOCKLIST}

        ## Already implemented in the pbt-core framework (do NOT reproduce)
        {', '.join(EXISTING_OPS)}

        ## Already in catalog — do NOT duplicate (name or mechanism)
        {json.dumps(catalog_names, indent=2) if catalog_names else '[]'}

        ## Spark expressions already covered (avoid same function family / same pattern)
        {chr(10).join(catalog_mechanisms) if catalog_mechanisms else 'None yet.'}

        ## Past failure lessons
        {lessons_text}

        ## Your task
        Pick ONE new (PySpark-builtin, Python-UDF) pair that:
        - Is semantically equivalent on well-typed non-null inputs
        - Is NOT in the lists above
        - Is expressible with col_types ∈ {{'int','float','double','string','bool','date'}}
        - For col_types=['date']: PySpark passes date values to UDFs as datetime.date objects;
          guard None as usual; use DateType() for date→date or IntegerType() for date→int UDFs

        ## NON-TRIVIALITY REQUIREMENT (important)
        The pair must have genuine semantic interest — a reader should NOT immediately say
        "of course these are the same." Reject trivially-equivalent pairs like:
        - col + 1  vs  lambda x: x + 1   (same arithmetic, just different syntax)
        - -col     vs  lambda x: -x       (same negation)
        - ~col     vs  lambda x: not x    (same boolean NOT)
        - F.concat(a,b)  vs  lambda x,y: x+y   (same concatenation)
        - A UDF that is simply `lambda x: x` or any identity — trivially true with no edge cases.
        A good pair uses DIFFERENT abstractions that happen to agree: a SQL built-in
        function vs a Python string/math method where edge cases (unicode, empty input,
        boundary values, null propagation) make the equivalence non-obvious.

        Also reject STRUCTURAL DUPLICATES of catalog entries: before proposing, check whether
        the same mechanism (same Spark function family, same algorithmic pattern) already appears
        in the catalog with only a parameter or charset changed. The abstraction used must be new,
        not just the constant. Example: if the catalog already has F.rpad with one width and
        fill-char, do not propose another F.rpad with a different width and fill-char.

        Output the property CARD in this exact format:

        # <ClassName>

        **statement**: <one sentence: what must hold for all inputs, and why it is non-trivial>

        **notes**: <how null / NaN / inf are handled on both sides; any known divergence points; comparison method>

        Then output ONE ```json ... ``` block:
        {{
          "name": "<ClassName>",
          "col_types": ["<type>", ...],
          "is_bool": false,
          "output_type": "",
          "rationale": "<one sentence why this pair is interesting>"
        }}
    """)


def build_instantiate_prompt(spec_json: dict) -> str:
    return textwrap.dedent(f"""\
        Based on the property spec above, implement the SimplePairedExpr subclass.

        ## Template
        ```python
        {TEMPLATE_CONTEXT}
        ```

        ## Target property
        {json.dumps(spec_json, indent=2)}

        ## Rules
        1. Output ONLY the class definition — no imports, no extra code, no usage example.
        2. Class name must be exactly: {spec_json.get('name', 'MyExpr')}
        3. col_types = {spec_json.get('col_types', ['int'])}
        4. is_bool   = {spec_json.get('is_bool', False)}
        5. output_type = "{spec_json.get('output_type', '')}"
        6. emit_pyspark_str must use F.<fn> notation (F is pyspark.sql.functions).
        7. emit_udf_str must end with ({', '.join(f'{{cols[{i}]}}' for i in range(len(spec_json.get('col_types', ['int']))))})).
        8. UDF lambda MUST handle None: if x is None: return None.
        {LEAN_UNSAFE_BLOCKLIST}

        Output EXACTLY one ```python ... ``` block. Nothing else.
    """)


def build_failure_analysis_prompt(class_code: str, failures: list[dict]) -> str:
    failure_text = "\n\n".join(
        f"--- test_{f['index']} ---\n{f['traceback']}" for f in failures
    )
    return textwrap.dedent(f"""\
        The following SimplePairedExpr subclass was tested and FAILED.

        ## Generated class
        ```python
        {class_code}
        ```

        ## Test failures
        {failure_text}

        ## Task
        1. Identify the root cause (max 6 bullets).
        2. Classify scope:
           - "general"       — affects any SimplePairedExpr (wrong arg passing, null guard missing, etc.)
           - "expr_specific" — specific to this operation's semantics

        Output EXACTLY one ```json ... ``` block:
        {{
          "scope": "general" | "expr_specific",
          "failure_summary": "- bullet 1\\n- bullet 2\\n..."
        }}
    """)
