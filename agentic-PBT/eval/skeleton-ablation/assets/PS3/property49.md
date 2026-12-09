# P49 — RegrSxySelfNullIffPartitionRegrSxysEmpty

**statement**: `regr_sxy(val, val)` over the whole table is null if and only if `array_compact(collect_list(partition regr_sxy(val, val)))` is empty (every per-key result is null), because `regr_sxy` requires at least one non-null (y, x) pair and the global computation is defined exactly when some key group is defined.

**notes**: This is a definedness-only iff check. Spark `regr_sxy(y, x)` computes the corrected cross-product sum over non-null (y, x) pairs. Global null iff all per-key results null. If the input is empty, both sides are null — vacuously satisfied.
