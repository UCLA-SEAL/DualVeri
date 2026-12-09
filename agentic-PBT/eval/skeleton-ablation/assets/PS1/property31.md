# P31 — ArrayContainsZeroReverseInvariant

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(array_contains(reverse(arr), 0), false)` with `coalesce(array_contains(arr, 0), false)` yields identical results, because reversing preserves element membership.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
