# P77 — FirstRespectNullsNonNullMemberOfPartitionFirsts

**statement**: When `first(val, ignorenulls=False)` over the whole table is non-null, the global result must be a member of the set of non-null per-key `first(val, ignorenulls=False)` values, because the global first value is drawn from some row, which belongs to exactly one key group.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 if numeric comparison is needed. Spark `first(respectNulls=True)` can return null if the first row in a group is null. The membership check only applies when the global result is non-null; if non-null, it must appear in `array_compact(collect_list(partition_first))`. If all per-key results are null, and the global result is null too, vacuously satisfied.
