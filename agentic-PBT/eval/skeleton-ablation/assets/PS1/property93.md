# P93 — ExistsNegativeFlattenDoubleRepeatInvariant

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(exists(flatten(transform(arr, x -> array_repeat(x, 2))), x -> x is not null and x < 0), false)` with `coalesce(exists(arr, x -> x is not null and x < 0), false)` yields identical results, because repeating each element twice and flattening preserves the existence of negative values.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
