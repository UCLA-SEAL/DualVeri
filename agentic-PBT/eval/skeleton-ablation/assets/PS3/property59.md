# P59 — RegrInterceptSelfAnyPartitionDefinedEqualsPartitionMin

**statement**: When any per-key `regr_intercept(val, val)` is defined, the minimum of per-key defined `regr_intercept(val, val)` results must equal the global `regr_intercept(val, val)`, because all defined partition self-intercepts equal 0 (since `slope * mean = mean` implies intercept = 0), and `array_min` of a set of equal values equals that value.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. Spark `regr_intercept(y, x)` for self-regression (y=x=val) is defined as `mean(val) - regr_slope(val,val) * mean(val) = 0`. All defined per-key intercepts equal 0; `array_min` of non-null intercepts equals 0, matching the global value. If all per-key results are null, vacuously satisfied.
