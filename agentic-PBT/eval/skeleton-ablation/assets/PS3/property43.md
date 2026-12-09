# P43 — RegrAvgxSelfNullIffPartitionRegrAvgxsEmpty

**statement**: `regr_avgx(val, val)` over the whole table is null if and only if `array_compact(collect_list(partition regr_avgx(val, val)))` is empty (every per-key result is null), because `regr_avgx` requires at least one non-null (y, x) pair and the global computation is defined exactly when some key group is defined.

**notes**: This is a definedness-only iff check. Spark `regr_avgx(y, x)` computes the mean of x over rows where both y and x are non-null; with self-regression `regr_avgx(val, val)`, this equals the mean of val over non-null rows. Global null iff all per-key results null. If the input is empty, both sides are null — vacuously satisfied.
