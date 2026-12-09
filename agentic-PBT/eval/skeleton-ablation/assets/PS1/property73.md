# P73 — CountEvenFilterReverseInvariant

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(reverse(arr), x -> x is not null and x % 2 = 0))` with `size(filter(arr, x -> x is not null and x % 2 = 0))` yields identical results, because reversing preserves the multiset of elements including their parity.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
