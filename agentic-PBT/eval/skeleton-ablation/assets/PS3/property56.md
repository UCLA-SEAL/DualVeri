# P56 — CovarSampSelfAnyPartitionDefinedImpliesGlobalNonNegative

**statement**: If any per-key `covar_samp(val, val)` is defined (non-null), then the global `covar_samp(val, val)` must be defined (non-null) and non-negative, because the existence of a key group with at least two non-null pairs certifies the global computation is defined, and sample self-covariance (sample variance) is always non-negative.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 on the non-negativity check. Spark `covar_samp(val, val)` equals the sample variance of val, which requires n ≥ 2 non-null pairs and is always non-negative when defined. The recombination uses `array_size(array_compact(partition covar_samp(val, val)))`; if positive, the global result must be defined and ≥ 0. If all per-key results are null, vacuously satisfied.
