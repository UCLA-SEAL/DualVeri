# P88 — ArrayAggSortedDistinctMinFlattenEqualsGlobalSortedDistinctMin

**statement**: `array_min(array_distinct(sort_array(flatten(collect_list(partition_array_agg)))))` equals `array_min(array_distinct(sort_array(array_agg(val))))` globally, because the minimum of the distinct value set (after sort and deduplication) is invariant under partitioned aggregation and flattening.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. val_types = int; `sort_array` ascending then `array_distinct` deduplicates (redundant for sorted arrays but valid); `array_min` extracts the minimum. The minimum of the distinct values equals the overall minimum non-null distinct value. If all inputs are null, both sides are null — vacuously satisfied.
