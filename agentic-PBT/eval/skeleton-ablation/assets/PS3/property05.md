# P05 — StddevPopGeqPartitionMin

**statement**: `stddev_pop(val)` over the whole table is ≥ the minimum per-key `stddev_pop(val)`, because population variance decomposes into non-negative within-group and between-group components, so the global population standard deviation cannot fall below the smallest non-null per-partition population standard deviation.


**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. Spark `stddev_pop` ignores null values; groups whose values are all null produce null and should not contribute to the minimum. If all input values are null, both sides are null — treat as vacuously satisfied.
