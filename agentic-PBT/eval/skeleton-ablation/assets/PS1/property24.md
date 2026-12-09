# P24 — ForallNonNegativeDistinctInvariant

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(forall(array_distinct(arr), x -> x >= 0), true)` with `coalesce(forall(arr, x -> x >= 0), true)` yields identical results, because removing duplicates preserves the set of values that determines universal non-negativity.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
