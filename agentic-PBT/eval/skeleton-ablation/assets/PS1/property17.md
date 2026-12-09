# P17 — ExistsNegativeArraySortInvariant

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(exists(array_sort(arr), x -> x is not null and x < 0), false)` with `coalesce(exists(arr, x -> x is not null and x < 0), false)` yields identical results, because sorting preserves the presence or absence of negative elements.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
