# P42 — ForallNonNegativeNullsAsTrueVsNonNullFilter

**statement**: In any Spark workload on arbitrary data, replacing `forall(arr, x -> x is null or x >= 0)` with `coalesce(forall(filter(arr, x -> x is not null), x -> x >= 0), true)` yields identical results, because treating nulls as satisfying the predicate is equivalent to filtering them out first.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
