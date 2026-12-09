# P96 — ArrayAggCompactSortedMinFlattenEqualsGlobalCompactSortedMin

**statement**: `array_min(sort_array(array_compact(flatten(collect_list(partition_array_agg)))))` equals `array_min(sort_array(array_compact(array_agg(val))))` globally, because null removal and minimum extraction are order-insensitive and invariant under partitioned aggregation and flattening.

**notes**: Exact integer, no floating-point tolerance needed (epsilon = 0 per catalog). val_types = int; `array_compact` removes nulls, `sort_array` ascending sorts non-null values, `array_min` extracts the minimum (first element after ascending sort). The minimum non-null value is invariant. If all inputs are null, both sides are null — vacuously satisfied.
