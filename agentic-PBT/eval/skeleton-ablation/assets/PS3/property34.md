# P34 — StddevPopNullIffNoPartitionStddevPop

**statement**: `stddev_pop(val)` over the whole table is null if and only if `array_compact(collect_list(partition stddev_pop))` is empty (every per-key `stddev_pop(val)` is null), because the global population standard deviation is defined exactly when at least one key group has at least one non-null value.

**notes**: This is a definedness-only check. Spark `stddev_pop` returns null only when all values in the group are null (single-value groups return 0, unlike `stddev_samp`). The compacted array of per-key results is empty iff all per-key results are null iff global is null. If the input is empty, both sides are null — vacuously satisfied.
