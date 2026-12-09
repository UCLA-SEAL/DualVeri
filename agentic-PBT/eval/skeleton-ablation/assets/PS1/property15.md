# P15 — SizeArrayDistinctReverseInvariant

**statement**: In any Spark workload on arbitrary data, replacing `size(array_distinct(reverse(arr)))` with `size(array_distinct(arr))` yields identical results, because reversing does not change which distinct elements the array contains.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
