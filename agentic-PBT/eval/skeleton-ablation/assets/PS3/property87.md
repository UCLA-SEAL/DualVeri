# P87 — ArrayAggShuffleDistinctSizeFlattenEqualsGlobalShuffleDistinctSize

**statement**: `array_size(array_distinct(shuffle(flatten(collect_list(partition_array_agg)))))` equals `array_size(array_distinct(shuffle(array_agg(val))))` globally, because the distinct element count is invariant under permutation and under partitioned aggregation followed by flattening.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 if needed, but this is an integer size check. val_types = int; `shuffle` permutes elements (does not affect distinct count), then `array_distinct` deduplicates. The distinct count of the global multiset equals the distinct count of the flattened per-key multiset. If the input is empty, both sides are 0 — vacuously satisfied.
