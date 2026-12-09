# P99 — StringArrayInsertMiddleJoinNullReplacement

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y, z: ('<NULL>' if x is None else x) + '|' + ('<NULL>' if y is None else y) + '|' + ('<NULL>' if z is None else z)` with the built-in `F.array_join(F.array_insert(F.array(col_a, col_c), 2, col_b), '|', '<NULL>')` yields identical per-row results, because Spark's 1-based array insertion and null-aware array serialization and an explicit Python tuple serialization agree on the resulting pipe-delimited string.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
