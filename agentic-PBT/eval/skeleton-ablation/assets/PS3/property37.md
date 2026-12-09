# P37 — CovarPopSelfDefinedIffAnyPartitionCovarPopDefined

**statement**: `covar_pop(val, val)` over the whole table is defined (non-null) if and only if at least one per-key `covar_pop(val, val)` is defined (non-null), because the global self-covariance requires at least one non-null (val, val) pair, and that pair belongs to exactly one key group.

**notes**: This is a definedness-only iff check. Spark `covar_pop` requires at least one non-null (x, y) pair; with self-covariance `covar_pop(val, val)`, this equals the population variance. The recombination uses `array_size(array_compact(partition covar_pop results))`; global is defined iff that count is positive. If all inputs are null, both sides are null — vacuously satisfied.
