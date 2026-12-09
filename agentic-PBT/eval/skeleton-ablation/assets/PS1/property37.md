# P37 — SizeFilterSortNegative

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(array_sort(arr), x -> x < 0))` with `size(filter(arr, x -> x < 0))` yields identical results, because sorting preserves the multiset of elements including their signs.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
