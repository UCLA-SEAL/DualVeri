# P47 — ExistsNegativeVsArrayMinNegative

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(exists(arr, x -> x is not null and x < 0), false)` with `coalesce(array_min(arr), 0) < 0` yields identical results, because a non-null negative element exists exactly when the non-null minimum is less than zero.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
