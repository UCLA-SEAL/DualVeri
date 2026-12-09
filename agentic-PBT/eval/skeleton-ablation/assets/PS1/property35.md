# P35 — SizeArrayUnionEmptyVsDistinct

**statement**: In any Spark workload on arbitrary data, replacing `size(array_union(arr, cast(array() as array<int>)))` with `size(array_distinct(arr))` yields identical results, because unioning with an empty array introduces no new elements and produces the same distinct set.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
