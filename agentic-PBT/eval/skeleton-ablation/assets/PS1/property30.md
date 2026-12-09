# P30 — ExistsPositiveVsArrayMaxPositive

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(exists(arr, x -> x is not null and x > 0), false)` with `coalesce(array_max(arr), 0) > 0` yields identical results, because a positive element exists exactly when the non-null maximum exceeds zero.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
