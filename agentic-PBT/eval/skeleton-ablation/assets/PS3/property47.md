# P47 — RegrSxxNullIffPartitionRegrSxxsEmpty

**statement**: `regr_sxx(val, val)` over the whole table is null if and only if `array_size(array_compact(collect_list(partition_results)))` is 0 (every per-key `regr_sxx(val, val)` is null), because `regr_sxx` requires at least one non-null (y, x) pair and the global computation is defined exactly when some key group is defined.

**notes**: Exact integer logic for the definedness check; no floating-point tolerance needed (epsilon = 0 per catalog). Spark `regr_sxx(y, x)` computes the x corrected sum of squares over non-null (y, x) pairs. This is a definedness-only iff check. If the input is empty, both sides are null — vacuously satisfied.
