# P42 — FirstIgnoreNullsNullIffPartitionFirstsEmpty

**statement**: `first(val, ignorenulls=True)` over the whole table is null if and only if `array_size(array_compact(collect_list(partition first(val, ignorenulls=True))))` is 0 (every per-key result is null), because the global first non-null value is null exactly when no key group contains any non-null value.

**notes**: Exact integer, no floating-point tolerance needed. This is a definedness-only iff check; it avoids the nondeterminism of which specific non-null value is returned by `first`. Spark `first(ignorenulls=True)` returns null when all values in the group are null. If the input is empty, both sides are null — vacuously satisfied.
