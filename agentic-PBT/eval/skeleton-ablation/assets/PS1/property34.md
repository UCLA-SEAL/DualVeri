# P34 — ArrayExceptEmptyVsDistinctSize

**statement**: In any Spark workload on arbitrary data, replacing `size(array_except(arr, cast(array() as array<int>)))` with `size(array_distinct(arr))` yields identical results, because subtracting a typed empty array preserves all distinct input elements.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
