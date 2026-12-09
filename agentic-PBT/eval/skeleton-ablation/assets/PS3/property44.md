# P44 — SumDistinctNullIffPartitionSumDistinctsEmpty

**statement**: `sum_distinct(val)` over the whole table is null if and only if `array_size(array_compact(collect_list(partition sum_distinct)))` is 0 (every per-key `sum_distinct(val)` is null), because the global sum of distinct values is defined exactly when at least one key group has at least one non-null value.

**notes**: Exact integer, no floating-point tolerance needed (this is a definedness-only check). Spark `sum_distinct` ignores null values and returns null when all values in a group are null. Although the numeric value of `sum_distinct` is not generally decomposable from per-key distinct sums, its null/non-null status decomposes exactly. If the input is empty, both sides are null — vacuously satisfied.
