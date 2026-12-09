# P12 — SizeFilterReverseNegative

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(reverse(arr), x -> x < 0))` with `size(filter(arr, x -> x < 0))` yields identical results, because reversing preserves the multiset of elements.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
