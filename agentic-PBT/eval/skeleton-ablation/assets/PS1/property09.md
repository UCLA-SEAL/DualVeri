# P09 — ArrayExceptSelfIsEmptySize

**statement**: In any Spark workload on arbitrary data, replacing `size(array_except(arr, arr))` with `0` yields identical results, because array_except removes every distinct element of arr from itself, leaving an empty array.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
