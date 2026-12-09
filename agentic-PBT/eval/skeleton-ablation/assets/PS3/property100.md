# P100 — ArrayAggCompactShuffleMaxFlattenEqualsGlobalCompactShuffleMax

**statement**: `array_max(array_compact(shuffle(flatten(collect_list(partition_array_agg)))))` equals `array_max(array_compact(shuffle(array_agg(val))))` globally, because null removal and maximum extraction are invariant under permutation and under partitioned aggregation followed by flattening.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. val_types = int; array_compact removes nulls, shuffle permutes remaining elements, array_max extracts the maximum non-null value (order-insensitive). The maximum non-null value is the same globally as after flatten. If all inputs are null, both sides are null — vacuously satisfied.
