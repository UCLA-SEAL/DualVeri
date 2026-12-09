# P75 — ArrayAggSortedMinFlattenEqualsGlobalSortedMin

**statement**: `array_min(sort_array(flatten(collect_list(partition_array_agg))))` equals `array_min(sort_array(array_agg(val)))` globally, because the minimum of an integer array is invariant under sorting and under partitioned aggregation followed by flattening.

**notes**: Exact integer, no floating-point tolerance needed (epsilon = 0 per catalog). val_types = int; `sort_array` (ascending) is applied before `array_min`, but since `array_min` is order-insensitive, the sort is redundant for the scalar result — the property still holds because flattening per-key arrays reconstructs the full multiset. If all inputs are null, both sides are null — vacuously satisfied.
