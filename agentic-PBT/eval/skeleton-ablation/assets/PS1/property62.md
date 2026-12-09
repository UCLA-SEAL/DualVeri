# P62 — SizeIntersectNegativeFilterVsDistinctFilter

**statement**: In any Spark workload on arbitrary data, replacing `size(array_intersect(arr, filter(arr, x -> x is not null and x < 0)))` with `size(array_distinct(filter(arr, x -> x is not null and x < 0)))` yields identical results, because intersecting arr with its own negative subarray has the same distinct element set as array_distinct of that subarray.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
