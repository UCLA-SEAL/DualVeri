# P46 — RegrSyySelfNullIffPartitionRegrSyysEmpty

**statement**: `regr_syy(val, val)` over the whole table is null if and only if `array_size(array_compact(collect_list(partition_regr_syy)))` is 0 (every per-key `regr_syy(val, val)` is null), because `regr_syy` requires at least one non-null (y, x) pair and the global computation is defined exactly when some key group is defined.

**notes**: This is a definedness-only iff check. Spark `regr_syy(y, x)` computes the y corrected sum of squares over non-null (y, x) pairs. Global null iff all per-key results null. If the input is empty, both sides are null — vacuously satisfied.
