# P05 — ArrayIntersectSelfVsDistinctSize

**statement**: In any Spark workload on arbitrary data, replacing `size(array_intersect(arr, arr))` with `size(array_distinct(arr))` yields identical results, because intersecting an array with itself yields the same distinct element set as array_distinct.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
