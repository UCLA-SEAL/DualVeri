# P96 — ForallEvenReverseInvariant

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(forall(reverse(arr), x -> x is not null and x % 2 = 0), true)` with `coalesce(forall(arr, x -> x is not null and x % 2 = 0), true)` yields identical results, because reversing preserves the set of predicate truth values for evenness.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
