# P39 — SizeIntersectWithUnionSelfVsDistinct

**statement**: In any Spark workload on arbitrary data, replacing `size(array_intersect(arr, array_union(arr, arr)))` with `size(array_distinct(arr))` yields identical results, because array_union(arr, arr) equals array_distinct(arr), and intersecting arr with all of its own distinct elements yields exactly that distinct set.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
