# P88 — ExistsNullVsArrayContainsIsNullTransform

**statement**: In any Spark workload on arbitrary data, replacing `exists(arr, x -> x is null)` with `array_contains(transform(arr, x -> x is null), true)` yields identical results, because mapping each element to its nullness and checking for true is equivalent to directly testing existence of a null element.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
