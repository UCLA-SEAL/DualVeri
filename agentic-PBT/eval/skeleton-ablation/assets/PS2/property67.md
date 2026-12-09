# P67 — IntNullIfEqualSqlThreeValued

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y: None if (y is not None and x == y) else x` with the built-in `F.nullif(col_a, col_b)` yields identical per-row results, because Spark SQL `NULLIF` with three-valued null semantics and an explicit Python conditional over nullable integers agree.

**notes**: Both sides return null when any input is null. Output is exact integer.
