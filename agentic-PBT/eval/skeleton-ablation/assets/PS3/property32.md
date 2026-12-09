# P32 — PercentileApproxOneEqualsPartitionMax

**statement**: `percentile_approx(val, 1.0)` over the whole table equals the maximum per-key `percentile_approx(val, 1.0)`, because the 100th approximate percentile is exactly the non-null maximum, and the global maximum equals the maximum of per-key maxima.

**notes**: Result is an integer when `val` is integer; exact equality, no floating-point tolerance needed. Spark `percentile_approx` ignores null values; groups with only null values produce null. The per-key results are combined using `array_max`. If all inputs are null, both sides are null — treat as vacuously satisfied.
