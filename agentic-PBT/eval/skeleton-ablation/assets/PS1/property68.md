# P68 — ExistsEvenDistinctInvariant

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(exists(array_distinct(arr), x -> x is not null and x % 2 = 0), false)` with `coalesce(exists(arr, x -> x is not null and x % 2 = 0), false)` yields identical results, because deduplication preserves the existence of any even element.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
