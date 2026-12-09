# P14 — TryAvgBoundedByPartitionTryAvgs

**statement**: `try_avg(val)` over the whole table lies between the minimum and maximum per-key `try_avg(val)` values, because the global average is a weighted average of the non-null partition averages.


**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 on both bounds. Spark `try_avg` ignores null values; groups whose values are all null produce null and should not contribute to the bounds. If all input values are null, both bounds are null — treat as vacuously satisfied.
