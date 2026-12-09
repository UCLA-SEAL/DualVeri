# P50 — TryAvgNullIffPartitionTryAvgsEmpty

**statement**: `try_avg(val)` over the whole table is null if and only if `array_size(array_compact(collect_list(partition_try_avgs)))` is 0 (every per-key `try_avg(val)` is null), because the global null-tolerant average is defined exactly when at least one key group has at least one non-null value.

**notes**: This is a definedness-only check (null vs. non-null); no numeric comparison is performed. Spark `try_avg` behaves like `avg` but returns null on overflow instead of throwing; it also returns null when all values in a group are null. The property asserts the global result is null exactly when every per-key result is null. If the input is empty, both sides are null — vacuously satisfied.
