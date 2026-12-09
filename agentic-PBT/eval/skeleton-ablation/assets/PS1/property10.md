# P10 — ArrayMinDistinctInvariant

**statement**: In any Spark workload on arbitrary data, replacing `array_min(array_distinct(arr))` with `array_min(arr)` yields identical results, because deduplicating does not affect the minimum non-null element.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
