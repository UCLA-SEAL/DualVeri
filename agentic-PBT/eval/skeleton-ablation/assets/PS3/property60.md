# P60 — RegrR2SelfDefinedPartitionMaxEqualsGlobal

**statement**: When any per-key `regr_r2(val, val)` is defined, the maximum of per-key `regr_r2(val, val)` results (via `array_max(array_compact(...))`) equals the global `regr_r2(val, val)`, because all defined partition self-R² values equal 1.0 and `array_max` of a set of equal values equals that value.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. Spark `regr_r2(y, x)` for self-regression (y=x=val) always equals 1.0 when defined (requires nonzero variance within the group), since the fit is exact. All defined per-key results equal 1.0; `array_max` of non-null values equals 1.0, matching the global. If all per-key results are null, vacuously satisfied.
