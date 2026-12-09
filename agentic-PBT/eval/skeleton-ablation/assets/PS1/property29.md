# P29 — ArrayMaxDistinctInvariant

**statement**: In any Spark workload on arbitrary data, replacing `array_max(array_distinct(arr))` with `array_max(arr)` yields identical results, because deduplication cannot alter the maximum non-null value.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
