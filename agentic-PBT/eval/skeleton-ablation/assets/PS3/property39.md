# P39 — VarPopNullIffNoPartitionVarPop

**statement**: `var_pop(val)` over the whole table is null if and only if `array_size(array_compact(collect_list(partition_results)))` is 0 (every per-key `var_pop(val)` is null), because the global population variance is defined exactly when at least one key group has at least one non-null value.

**notes**: This is a definedness-only iff check. Spark `var_pop` ignores nulls and returns 0 for single-element groups (unlike `var_samp`, which returns null for n < 2). Global null iff all per-key results null. If the input is empty, both sides are null — vacuously satisfied.
