# P48 — NullCountFilterSortInvariant

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(array_sort(arr), x -> x is null))` with `size(filter(arr, x -> x is null))` yields identical results, because sorting preserves the number of null elements.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
