# P82 — ArrayMaxSortInvariant

**statement**: In any Spark workload on arbitrary data, replacing `array_max(array_sort(arr))` with `array_max(arr)` yields identical results, because sorting preserves the multiset of non-null elements and array_max is order-insensitive.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
