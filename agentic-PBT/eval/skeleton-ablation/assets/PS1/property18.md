# P18 — ForallNonNegativeReverseInvariant

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(forall(reverse(arr), x -> x >= 0), true)` with `coalesce(forall(arr, x -> x >= 0), true)` yields identical results, because reversing preserves the multiset of elements and therefore the universal non-negativity predicate.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
