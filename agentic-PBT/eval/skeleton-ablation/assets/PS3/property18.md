# P18 — RegrSxySelfGeqPartitionMax

**statement**: `regr_sxy(val, val)` (self cross-deviation, which equals the sum of squared deviations) over the whole table is ≥ the maximum per-key `regr_sxy(val, val)`, because self cross-deviation decomposes into within-key squared deviations plus a non-negative between-key dispersion term.


**notes**: Both arguments to `regr_sxy` must be the same column. Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. Spark `regr_sxy` ignores rows where either argument is null; groups with no valid pairs produce null and should not contribute to the maximum. If all inputs are null, both sides are null — treat as vacuously satisfied.
