# P84 — ExistsZeroOrOneVsArrayIntersectSize

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(exists(arr, x -> x is not null and (x = 0 or x = 1)), false)` with `size(array_intersect(arr, array(0, 1))) > 0` yields identical results, because the intersection with [0, 1] is non-empty exactly when a null-safe exists finds an element equal to 0 or 1.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
