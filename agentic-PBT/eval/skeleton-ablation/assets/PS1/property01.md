# P01 — SizeReverse

**statement**: In any Spark workload on arbitrary data, replacing `size(reverse(arr))` with `size(arr)` yields identical results, because reversing an array preserves its cardinality.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
