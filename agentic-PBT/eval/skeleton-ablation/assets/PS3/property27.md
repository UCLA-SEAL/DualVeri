# P27 — StddevSampDefinedIfAnyPartitionStddevSampDefined

**statement**: If any per-key `stddev_samp(val)` is defined (non-null), then the global `stddev_samp(val)` must also be defined (non-null), because at least one key group has two or more non-null values, so the global computation over the same rows also has at least two non-null values.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 if numeric comparison is needed, but this is a definedness-only check. Spark `stddev_samp` returns null when there are fewer than two non-null values (n < 2). The recombination uses `array_compact` to filter out null per-key results; the property holds if the compact array is non-empty and the global result is non-null. If all per-key results are null, vacuously satisfied.
