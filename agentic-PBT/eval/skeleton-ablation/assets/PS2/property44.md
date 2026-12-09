# P44 — DoubleNanvlNullOnReplacementNaN

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF (pseudocode: `lambda x, y: (None if y != y or y is None else y) if x != x else x`) with the built-in `F.nanvl(col_a, F.when(F.isnan(col_b), None).otherwise(col_b))` yields identical per-row results, because Spark's NaN-aware value selection and a Python self-inequality NaN idiom agree while explicitly separating NaN behavior from NULL propagation.

**notes**: Both sides return null when any input is null. Output is floating-point; a small tolerance ε may be needed for boundary cases.
