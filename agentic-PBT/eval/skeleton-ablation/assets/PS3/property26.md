# P26 — RegrInterceptSelfDefinedPartitionsEqualGlobal

**statement**: Every defined (non-null) per-key `regr_intercept(val, val)` must equal the global `regr_intercept(val, val)` within tolerance, because self-regression always yields an intercept of 0 when variance is non-zero, independent of the key partition.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. The self-regression intercept is defined as `mean(y) - slope * mean(x) = mean(val) - 1 * mean(val) = 0` when `regr_slope(val, val) = 1`. The check iterates over all non-null per-key intercept values and verifies each equals the global intercept. If all per-key results are null, the property is vacuously satisfied.
