# P69 — SizeIntersectReverseVsDistinct

**statement**: In any Spark workload on arbitrary data, replacing `size(array_intersect(arr, reverse(arr)))` with `size(array_distinct(arr))` yields identical results, because reversing preserves the element set and intersecting with the reversed version yields exactly the distinct elements.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
