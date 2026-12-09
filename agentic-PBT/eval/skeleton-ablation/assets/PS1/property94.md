# P94 — ForallNonPositiveNullsAllowedVsArrayMax

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(forall(arr, x -> x is null or x <= 0), true)` with `coalesce(array_max(arr), 0) <= 0` yields identical results, because every non-null element being ≤ 0 is equivalent to the non-null maximum being ≤ 0.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
