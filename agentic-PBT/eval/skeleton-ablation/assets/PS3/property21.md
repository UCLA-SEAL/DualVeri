# P21 — RegrR2SelfDefinedPartitionImpliesGlobalR2One

**statement**: If any per-key `regr_r2(val, val)` is defined (non-null), then the global `regr_r2(val, val)` must also be defined and equal to 1.0, because any non-degenerate key group certifies global non-degenerate variance and self-regression always yields perfect R².

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 on the comparison with 1.0. Spark `regr_r2` requires at least two non-null pairs with non-zero x-variance; it returns null when all values in a key group are identical or there are fewer than two non-null pairs. If all per-key results are null, the property is vacuously satisfied.
