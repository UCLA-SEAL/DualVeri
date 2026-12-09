# P72 — ForallEvenNullAsTrueVsAggregateAnd

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(forall(arr, x -> x % 2 = 0), true)` with `coalesce(aggregate(arr, true, (acc, x) -> acc and coalesce(x % 2 = 0, true)), true)` yields identical results, because both sides treat a null array as vacuously true (via the outer coalesce), and both treat null elements as satisfying the even predicate (forall propagates null to the outer coalesce; aggregate uses an element-level coalesce to treat null as true).

**notes**: The original property card had `aggregate(arr, true, (acc, x) -> acc and (x is null or x % 2 = 0))` on the RHS without an outer coalesce, which returns null (not true) when arr is null. The proof-origin adds `coalesce(..., true)` on the RHS, and simplifies the LHS predicate to `x % 2 = 0` (relying on null propagation and the outer coalesce). Requires Spark ≥ 3.1.
