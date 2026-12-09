# P26 — ExistsNegativeNonNullFilterPushdown

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(exists(arr, x -> x < 0), false)` with `coalesce(exists(filter(arr, x -> x is not null), x -> x < 0), false)` yields identical results, because null elements cannot satisfy `x < 0` and filtering them out first gives the same answer.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
