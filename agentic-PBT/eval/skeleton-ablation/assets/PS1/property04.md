# P04 — SizeArraySort

**statement**: In any Spark workload on arbitrary data, replacing `size(array_sort(arr))` with `size(arr)` yields identical results, because sorting changes element order but preserves array cardinality.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
