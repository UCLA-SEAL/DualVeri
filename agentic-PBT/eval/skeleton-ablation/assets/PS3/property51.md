# P51 — LastRespectNullsInPartitionLasts

**statement**: `last(val, ignorenulls=False)` over the whole table is either null and every non-null per-key `last(val, ignorenulls=False)` is also null, or it is a member of the set of non-null per-key `last(val, ignorenulls=False)` values, because the global last value must be drawn from some key group's last value.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 if numeric comparison is needed. With `respectNulls=True` (i.e., `ignorenulls=False`), `last` can return null if the last row in a group is null. The membership check is null-safe: if the global result is non-null, it must appear in `array_compact(collect_list(partition_last))`; if all per-key non-null results are null, the global result may be null. If the input is empty, both sides are null — vacuously satisfied.
