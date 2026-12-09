# P07 — MedianBoundedByPartitionMedians

**statement**: `median(val)` over the whole table lies between the minimum and maximum per-key `median(val)` values, because the global 50th percentile cannot fall outside the range of local medians.


**notes**: Returns a floating-point result (Spark interpolates for even-sized groups); use tolerance ε_abs = ε_rel = 1e-6 on both bounds. Spark `median` ignores null values; groups whose values are all null produce null and should not contribute to the bounds. If all input values are null, both sides are null — treat as vacuously satisfied. Edge case: highly unbalanced group sizes can stress the bounded claim.
