# P06 — ArrayDistinctSortSizeInvariant

**statement**: In any Spark workload on arbitrary data, replacing `size(array_distinct(array_sort(arr)))` with `size(array_distinct(arr))` yields identical results, because sorting preserves the multiset of values and therefore the distinct-element count.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
