# P46 — ExistsNegativeDistinctInvariant

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(exists(array_distinct(arr), x -> x is not null and x < 0), false)` with `coalesce(exists(arr, x -> x is not null and x < 0), false)` yields identical results, because removing duplicates does not change whether the array contains a negative element.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
