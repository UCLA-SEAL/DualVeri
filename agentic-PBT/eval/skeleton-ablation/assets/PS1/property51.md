# P51 — SizeArrayDistinctIdempotent

**statement**: In any Spark workload on arbitrary data, replacing `size(array_distinct(array_distinct(arr)))` with `size(array_distinct(arr))` yields identical results, because array_distinct is idempotent — a second pass produces no further change.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
