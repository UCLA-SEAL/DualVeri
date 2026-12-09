# P85 — BoolSqlAndKleeneTruthTable

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF that implements Kleene three-valued boolean AND explicitly, with the built-in `F.when(col_a == False or col_b == False, False).when(col_a.isNull() or col_b.isNull(), None).otherwise(True)` yields identical per-row results, because Spark SQL's three-valued boolean AND semantics and an explicit Python Kleene truth-table implementation agree, including the non-obvious false-dominates-null cases.

**notes**: Both sides return null when any input is null. Output is boolean.
