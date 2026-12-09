# P11 — DoubleIsNaNBySelfInequality

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x != x` with the built-in `F.isnan(col)` yields identical per-row results, because Spark's built-in NaN predicate agrees with Python's IEEE self-inequality idiom; the builtin's non-null-propagating semantics are handled explicitly on both sides.

**notes**: Both sides return null when any input is null. Output is boolean.
