# P58 — RegrR2SelfDefinedPartitionMaxEqualsGlobal

**statement**: When any per-key `regr_r2(val, val)` is defined, the maximum of per-key `regr_r2(val, val)` results equals the global `regr_r2(val, val)`, because all defined partition self-R² values equal 1.0 and the global self-R² is also 1.0 when defined.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. Spark `regr_r2(val, val)` is the coefficient of determination for self-regression; it equals 1.0 whenever it is defined (non-null), because self-regression always gives perfect fit. `array_max` of a set of 1.0 values equals 1.0, matching the global result. If all per-key results are null, vacuously satisfied.
