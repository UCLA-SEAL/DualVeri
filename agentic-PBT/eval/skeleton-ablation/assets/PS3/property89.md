# P89 — ArrayAggSortedDistinctMaxFlattenEqualsGlobalSortedDistinctMax

**statement**: `array_max(sort_array(array_distinct(flatten(collect_list(partition_array_agg)))))` equals `array_max(sort_array(array_distinct(array_agg(val))))` globally, because the maximum of the distinct value set (after deduplication and sort) is invariant under partitioned aggregation and flattening.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. val_types = int; `array_distinct` deduplicates, `sort_array` ascending canonicalizes, `array_max` extracts the maximum. The maximum of distinct non-null values is the same globally and after flatten. If all inputs are null, both sides are null — vacuously satisfied.
