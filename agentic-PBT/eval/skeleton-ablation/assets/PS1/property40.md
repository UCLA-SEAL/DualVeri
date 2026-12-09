# P40 — ExistsZeroVsSingletonIntersectSize

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(exists(arr, x -> x = 0), false)` with `size(array_intersect(arr, array(0))) > 0` yields identical results, because a null-safe existential zero check is equivalent to testing whether the intersection with the singleton [0] is non-empty.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
