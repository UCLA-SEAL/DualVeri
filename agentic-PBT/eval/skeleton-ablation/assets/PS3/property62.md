# P62 — AnyValueIgnoreNullsMemberOfPartitionAnyValues

**statement**: When `any_value(val, ignorenulls=True)` over the whole table is non-null, the global result must be a member of the set of non-null per-key `any_value(val, ignorenulls=True)` values, because the global chosen value must have come from some row, which belongs to exactly one key group.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 if numeric comparison is needed. Spark `any_value(ignorenulls=True)` picks an arbitrary non-null value; while the exact value is non-deterministic, it must equal one of the per-key choices. The recombination uses `array_distinct(array_compact(collect_list(partition_any_value)))`. If the global result is null, vacuously satisfied; if non-null, it must belong to the set.
