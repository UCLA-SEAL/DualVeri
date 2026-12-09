# P76 — SizeArrayExceptNegativesVsDistinctNonNegativeOrNullFilter

**statement**: In any Spark workload on arbitrary data, replacing `size(array_except(arr, filter(arr, x -> x is not null and x < 0)))` with `size(array_distinct(filter(arr, x -> x is null or x >= 0)))` yields identical results, because removing the negative subset from arr leaves exactly the distinct non-negative-or-null elements.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
