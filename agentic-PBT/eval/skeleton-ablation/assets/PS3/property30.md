# P30 — CovarSampSelfDefinedIfAnyPartitionCovarSampDefined

**statement**: If any per-key `covar_samp(val, val)` is defined (non-null), then the global `covar_samp(val, val)` must also be defined (non-null), because the existence of a key group with at least two non-null pairs guarantees the global self-covariance computation also has at least two non-null pairs.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 if numeric comparison is needed, but this is a definedness-only check. Spark `covar_samp` requires at least two non-null (x, y) pairs; `covar_samp(val, val)` is the sample self-covariance, which equals the sample variance. The recombination uses `array_compact`; the property holds when any per-key result is non-null and the global result is also non-null. If all per-key results are null, vacuously satisfied.
