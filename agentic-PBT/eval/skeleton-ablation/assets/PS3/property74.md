# P74 — ArrayAggCompactDistinctMinFlattenEqualsGlobalCompactDistinctMin

**statement**: `array_min(array_distinct(array_compact(flatten(collect_list(partition_array_agg)))))` equals `array_min(array_distinct(array_compact(array_agg(val))))` globally, because null removal and deduplication preserve the minimum non-null distinct value, which is invariant under partitioning and flattening.

**notes**: Exact integer, no floating-point tolerance needed (epsilon = 0 per catalog). val_types = int; `array_compact` removes nulls, `array_distinct` deduplicates, `array_min` finds the minimum of distinct non-null values. The minimum of the distinct non-null set is the same as the overall minimum non-null value. If all inputs are null, both sides are null — vacuously satisfied.
