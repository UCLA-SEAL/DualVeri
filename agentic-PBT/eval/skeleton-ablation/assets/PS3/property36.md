# P36 — CountDistinctZeroIffPartitionMaxZero

**statement**: `count_distinct(val)` over the whole table is 0 if and only if the maximum per-key `count_distinct(val)` is 0, because distinct count is zero globally exactly when every key group has zero distinct non-null values (i.e., all values are null).

**notes**: Exact integer, no floating-point tolerance needed. Spark `count_distinct` ignores null values and returns 0 when all values are null (unlike `count`, which also ignores nulls but `count_distinct` returns 0 for all-null input). Empty-array edge case: if there are no key groups, treat the per-key max as 0. If the input is empty, both sides are 0 — vacuously satisfied.
