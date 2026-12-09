# P36 — ArrayMinReverseInvariant

**statement**: In any Spark workload on arbitrary data, replacing `array_min(reverse(arr))` with `array_min(arr)` yields identical results, because reversing preserves all elements and array_min is order-insensitive.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
