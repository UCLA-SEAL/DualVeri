# P08 — RegrSxxGeqPartitionMax

**statement**: `regr_sxx(y, x)` over the whole table is ≥ the maximum per-key `regr_sxx(y, x)`, because the global corrected sum of squares for `x` decomposes into within-key sums plus a non-negative between-key dispersion term.


**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. Spark `regr_sxx` ignores rows where either argument is null; groups with no valid pairs produce null and should not contribute to the maximum. If all inputs are null, both sides are null — treat as vacuously satisfied.
