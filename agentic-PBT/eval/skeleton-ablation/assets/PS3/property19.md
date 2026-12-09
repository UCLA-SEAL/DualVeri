# P19 — FirstIgnoreNullsInPartitionFirsts

**statement**: `first(val, ignorenulls=True)` over the whole table is either null (no non-null value exists anywhere) or a member of the set of per-key `first(val, ignorenulls=True)` values.


**notes**: This is a membership check, not an inequality or equality: the global result must belong to the set of non-null per-key results. If every per-key result is null, the global result must also be null. Result is an integer; no floating-point tolerance needed.
