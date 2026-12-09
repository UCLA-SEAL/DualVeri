# P74 — ArrayMaxNonNullFilterInvariant

**statement**: In any Spark workload on arbitrary data, replacing `array_max(filter(arr, x -> x is not null))` with `array_max(arr)` yields identical results, because Spark's array_max already ignores null elements.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
