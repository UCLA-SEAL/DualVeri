# P75 — ExistsEvenNullAsFalseVsArrayContainsTransform

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(exists(arr, x -> x % 2 = 0), false)` with `coalesce(array_contains(transform(arr, x -> x % 2 = 0), true), false)` yields identical results, because both sides coalesce to false when no definite even element is found (null array or array with no non-null even element), and the transform-then-contains check is equivalent to exists for this predicate.

**notes**: The original property card had `array_contains(transform(arr, x -> x is not null and x % 2 = 0), true)` on the RHS without an outer coalesce, which returns null (not false) when arr is null. The proof-origin adds `coalesce(..., false)` on both sides and simplifies the predicate to `x % 2 = 0` (null elements propagate to a null predicate result, which is not equal to true, so they do not trigger the exists/contains). Requires Spark ≥ 3.1.
