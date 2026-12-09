# P73 — ArrayAggCompactDistinctMaxFlattenEqualsGlobalCompactDistinctMax

**statement**: `array_max(array_distinct(array_compact(flatten(collect_list(partition_array_agg)))))` equals `array_max(array_distinct(array_compact(array_agg(val))))` globally, because null removal and deduplication preserve the maximum non-null distinct value, which is invariant under partitioning and flattening.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. val_types = int; `array_compact` removes nulls, `array_distinct` deduplicates, `array_max` finds the maximum of distinct non-null values. The maximum of the distinct non-null set is the same as the overall maximum non-null value. If all inputs are null, both sides are null — vacuously satisfied.
