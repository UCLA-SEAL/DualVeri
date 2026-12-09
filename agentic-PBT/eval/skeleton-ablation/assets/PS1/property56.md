# P56 — SizeZeroNullAwarePartitionVsSize

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(arr, x -> x = 0 or x is null)) + size(filter(arr, x -> x is not null and x != 0))` with `size(arr)` yields identical results, because a null-aware zero/non-zero partition counts every element exactly once.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
