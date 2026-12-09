# P57 — StddevSampPartitionDefinedImpliesGlobalNonNegative

**statement**: If any per-key `stddev_samp(val)` is defined (non-null), then the global `stddev_samp(val)` must be defined (non-null) and non-negative, because the existence of a key group with at least two non-null values certifies the global computation is defined, and sample standard deviation is always non-negative.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 on the non-negativity check. Spark `stddev_samp` requires n ≥ 2 non-null values and always returns a non-negative result when defined. The recombination uses `array_size(array_compact(partition_results))`; if positive, the global result must be defined and ≥ 0. If all per-key results are null, vacuously satisfied.
