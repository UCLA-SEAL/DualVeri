# P55 — SizeIntersectDistinctSelf

**statement**: In any Spark workload on arbitrary data, replacing `size(array_intersect(arr, array_distinct(arr)))` with `size(array_distinct(arr))` yields identical results, because intersecting arr with its own distinct projection yields exactly the distinct element set.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
