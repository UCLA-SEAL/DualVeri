# P40 — MedianNullIffNoPartitionMedian

**statement**: `median(val)` over the whole table is null if and only if `array_size(array_compact(collect_list(partition_medians)))` is 0 (every per-key `median(val)` is null), because the global median is defined exactly when at least one key group has at least one non-null value.

**notes**: This is a definedness-only iff check. Spark `median` ignores null values and returns null only when all values in a group are null. The property is a null ↔ null check via the compacted array of per-key medians. If the input is empty, both sides are null — vacuously satisfied.
