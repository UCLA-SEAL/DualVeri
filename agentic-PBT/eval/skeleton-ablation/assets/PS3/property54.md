# P54 — VarSampAnyPartitionDefinedImpliesGlobalNonNegative

**statement**: If any per-key `var_samp(val)` is defined (non-null), then the global `var_samp(val)` must be defined (non-null) and non-negative, because the existence of a key group with at least two non-null values certifies the global computation is defined, and sample variance is always non-negative.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 on the non-negativity check. Spark `var_samp` requires at least two non-null values (n ≥ 2) and always returns a non-negative result when defined. The recombination uses `array_size(array_compact(partition var_samp values))`; if positive, the global result must be defined and ≥ 0. If all per-key results are null, vacuously satisfied.
