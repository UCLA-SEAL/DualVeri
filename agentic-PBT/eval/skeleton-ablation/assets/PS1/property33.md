# P33 — ForallNonNegativeVsArrayMin

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(forall(filter(arr, x -> x is not null), x -> x >= 0), true)` with `coalesce(array_min(arr), 0) >= 0` yields identical results, because universal non-negativity over non-null elements is equivalent to the non-null minimum being non-negative.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
