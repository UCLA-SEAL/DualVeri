# P45 — RegrAvgySelfNullIffPartitionRegrAvgysEmpty

**statement**: `regr_avgy(val, val)` over the whole table is null if and only if `array_size(array_compact(collect_list(partition_results)))` is 0 (every per-key `regr_avgy(val, val)` is null), because `regr_avgy` requires at least one non-null (y, x) pair and the global computation is defined exactly when some key group is defined.

**notes**: This is a definedness-only check (null vs. non-null); no numeric comparison is performed. Spark `regr_avgy(y, x)` computes the mean of y over rows where both y and x are non-null; with self-regression this equals the mean of val over non-null rows. The property asserts the global result is null exactly when every per-key result is null. If the input is empty, both sides are null — vacuously satisfied.
