# P49 — ArrayMinNonNullFilterInvariant

**statement**: In any Spark workload on arbitrary data, replacing `array_min(filter(arr, x -> x is not null))` with `array_min(arr)` yields identical results, because Spark's array_min already skips null elements.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
