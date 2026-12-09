# P63 — ExistsNegativeNullAsFalseVsAggregateOr

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(exists(arr, x -> x is not null and x < 0), false)` with `aggregate(arr, false, (acc, x) -> acc or (x is not null and x < 0))` yields identical results, because a null-normalised exists predicate is equivalent to a boolean OR aggregate over the same predicate.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
