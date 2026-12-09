# P59 — SizeArrayUnionDistinctAbsorption

**statement**: In any Spark workload on arbitrary data, replacing `size(array_distinct(array_union(arr, array_distinct(arr))))` with `size(array_distinct(arr))` yields identical results, because union with array_distinct(arr) introduces no elements beyond those already in arr.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
