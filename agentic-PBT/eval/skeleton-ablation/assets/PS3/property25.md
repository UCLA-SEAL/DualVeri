# P25 — SkewnessDefinedPartitionImpliesGlobalDefined

**statement**: If any per-key `skewness(val)` is defined (non-null), then the global `skewness(val)` must also be defined (non-null), because at least one key group has enough distinct non-null values to define skewness, and those values also exist in the global computation.

**notes**: Spark `skewness` returns null when there are fewer than three non-null values or when all values are identical; it does not require exactly ≥ 3 distinct values but needs non-zero variance among at least three rows. No numeric value comparison is made; this is a definedness-only check. If all per-key results are null, the property is vacuously satisfied.
