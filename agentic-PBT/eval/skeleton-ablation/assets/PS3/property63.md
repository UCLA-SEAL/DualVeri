# P63 — ModeDeterministicNullIffPartitionModesEmpty

**statement**: `mode(DETERMINISTIC)(val)` over the whole table is null if and only if `array_size(array_compact(collect_list(partition_mode)))` is 0 (every per-key deterministic mode is null), because the global mode is null exactly when every key group has only null values.

**notes**: Exact integer, no floating-point tolerance needed (epsilon = 0 per catalog). Spark deterministic mode returns null when all values in a group are null. This is a definedness-only iff check using the compacted array of per-key mode results. If the input is empty, both sides are null — vacuously satisfied.
