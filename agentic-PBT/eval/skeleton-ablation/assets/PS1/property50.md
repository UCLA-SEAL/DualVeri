# P50 — ArrayContainsCoalescedZeroVsExistsNullOrZero

**statement**: In any Spark workload on arbitrary data, replacing `array_contains(transform(arr, x -> coalesce(x, 0)), 0)` with `exists(arr, x -> x is null or x = 0)` yields identical results, because mapping nulls to zero makes zero-containment equivalent to checking for any null or zero in the original array, and both sides are NULL exactly when `arr` itself is NULL.

**notes**: Both expressions propagate NULL when `arr` is NULL — neither side has a coalesce/default wrapper. Requires Spark ≥ 3.1.
