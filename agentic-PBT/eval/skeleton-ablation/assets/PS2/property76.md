# P76 — IntAnyZero3ByArrayContains

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF that implements a null-aware three-valued membership test for zero, with the built-in `F.array_contains(F.array(col_a, col_b, col_c), 0)` yields identical per-row results, because Spark's null-aware array membership semantics and an explicitly three-valued Python predicate agree on detecting zero in three nullable integer inputs.

**notes**: Output follows three-valued logic: True if zero is found, False if absent and no nulls, null if absent but null elements present. Output is boolean.
