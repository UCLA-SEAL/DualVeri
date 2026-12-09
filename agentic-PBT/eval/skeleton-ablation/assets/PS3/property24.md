# P24 — AnyValueIgnoreNullsNullIffPartitionAnyValuesEmpty

**statement**: `any_value(val, ignorenulls=True)` over the whole table is null if and only if `array_compact(collect_list(partition_any_value))` is empty (every per-key `any_value(val, ignorenulls=True)` is null), because a non-null global value exists exactly when at least one key group has a non-null value.

**notes**: Exact integer, no floating-point tolerance needed. Spark `any_value(ignorenulls=True)` skips null rows and returns null only if all values in the group are null. The set of per-key results is compact-filtered; the property is a null-iff-all-null decomposability check. If the input is empty, both sides are null — vacuously satisfied.
