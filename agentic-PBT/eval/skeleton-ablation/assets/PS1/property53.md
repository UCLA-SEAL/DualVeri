# P53 — SizeArrayExceptByDistinctIsZero

**statement**: In any Spark workload on arbitrary data, replacing `size(array_except(arr, array_distinct(arr)))` with `0` yields identical results, because subtracting the full distinct set from arr leaves no remaining values.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
