# P06 — AvgBoundedByPartitionAvgs

**statement**: `avg(val)` over the whole table lies between the minimum and maximum non-null per-key `avg(val)` values, because the global average is a weighted average of the partition averages.


**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 on both the lower and upper bounds. Spark `avg` ignores null values; groups whose values are all null produce null and should not contribute to the bounds. If all input values are null, both the global result and both bounds are null — treat as vacuously satisfied.
