# P53 — MinBySelfNullIffPartitionMinBysEmpty

**statement**: `min_by(val, val)` over the whole table is null if and only if `array_size(array_compact(collect_list(partition min_by(val, val))))` is 0 (every per-key result is null), because the global self-ordered min_by is null exactly when all values across all key groups are null.

**notes**: Exact integer, no floating-point tolerance needed (epsilon = 0 per catalog). Spark `min_by(val, val)` returns the value associated with the minimum ordering value; with self-ordering this equals `min(val)`, so it is null iff all values are null. This is a definedness-only iff check. If the input is empty, both sides are null — vacuously satisfied.
