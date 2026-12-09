# P29 — KurtosisDefinedPartitionImpliesGlobalDefined

**statement**: If any per-key `kurtosis(val)` is defined (non-null), then the global `kurtosis(val)` must also be defined (non-null), because at least one key group has enough non-null rows to define kurtosis, and those rows also appear in the global computation.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 if numeric comparison is needed, but this is a definedness-only check. Spark `kurtosis` requires at least four non-null values with non-zero variance; it returns null for degenerate or too-small groups. No numeric value comparison is made. If all per-key results are null, the property is vacuously satisfied.
