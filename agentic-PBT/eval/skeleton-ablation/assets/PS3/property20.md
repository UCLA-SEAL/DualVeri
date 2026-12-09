# P20 — LastIgnoreNullsInPartitionLasts

**statement**: `last(val, ignorenulls=True)` over the whole table is either null (every per-key last non-null value is null) or a member of the set of per-key `last(val, ignorenulls=True)` values.


**notes**: This is a membership check: the global result must belong to the set of non-null per-key results. If every per-key result is null, the global result must also be null. Result is an integer; no floating-point tolerance needed.
