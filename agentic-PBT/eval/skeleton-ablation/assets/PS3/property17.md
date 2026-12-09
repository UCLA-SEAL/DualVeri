# P17 — PercentileApproxZeroEqualsPartitionMin

**statement**: `percentile_approx(val, 0.0)` over the whole table equals the minimum of the per-key `percentile_approx(val, 0.0)` values, because the 0th approximate percentile is exactly the non-null minimum in each aggregation domain.


**notes**: Result is an integer when `val` is integer; exact equality, no floating-point tolerance needed. Spark `percentile_approx` ignores null values; groups with only null values produce null. If all inputs are null, both sides are null — treat as vacuously satisfied.
