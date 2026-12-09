# P14 — ArrayMaxReverseInvariant

**statement**: In any Spark workload on arbitrary data, replacing `array_max(reverse(arr))` with `array_max(arr)` yields identical results, because reversing preserves all elements and array_max is order-insensitive.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
