# P52 — MaxBySelfNullIffPartitionMaxBysEmpty

**statement**: `max_by(val, val)` over the whole table is null if and only if `array_size(array_compact(collect_list(partition max_by(val, val))))` is 0 (every per-key result is null), because the global self-ordered max_by is null exactly when all values across all key groups are null.

**notes**: This is a definedness-only iff check. Spark `max_by(val, val)` returns the value associated with the maximum ordering value; with self-ordering this equals `max(val)`, so it is null iff all values are null. Global null iff all per-key results null. If the input is empty, both sides are null — vacuously satisfied.
