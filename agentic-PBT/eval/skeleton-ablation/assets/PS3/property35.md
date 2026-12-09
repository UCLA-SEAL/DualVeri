# P35 — AvgNullIffNoPartitionAvg

**statement**: `avg(val)` over the whole table is null if and only if `array_size(array_compact(collect_list(partition_avgs)))` is 0 (every per-key `avg(val)` is null), because the global average is defined exactly when at least one key group has at least one non-null value.

**notes**: This is a definedness-only null/non-null check. Spark `avg` ignores null values and returns null only when all values in a group are null. The property is an iff: global null ↔ all per-key avgs null. If the input is empty, both sides are null — vacuously satisfied.
