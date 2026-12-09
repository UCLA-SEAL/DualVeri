# P61 — ExistsNullDistinctInvariant

**statement**: In any Spark workload on arbitrary data, replacing `exists(array_distinct(arr), x -> x is null)` with `exists(arr, x -> x is null)` yields identical results, because deduplication does not change whether the array contains a null element.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
