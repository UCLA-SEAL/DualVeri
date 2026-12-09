# P25 — SizeDistinctNegativeFilterCommute

**statement**: In any Spark workload on arbitrary data, replacing `size(array_distinct(filter(arr, x -> x is not null and x < 0)))` with `size(filter(array_distinct(arr), x -> x is not null and x < 0))` yields identical results, because array_distinct and negative filtering commute on the set of unique negative integers.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
