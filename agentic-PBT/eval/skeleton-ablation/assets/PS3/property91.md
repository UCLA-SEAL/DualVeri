# P91 — ArrayAggSortedDistinctSizeFlattenEqualsGlobalSortedDistinctSize

**statement**: `array_size(array_distinct(sort_array(flatten(collect_list(partition_array_agg)))))` equals `array_size(array_distinct(sort_array(array_agg(val))))` globally, because the distinct element count is invariant under sorting and under partitioned aggregation followed by flattening.

**notes**: Exact integer, no floating-point tolerance needed (epsilon = 0 per catalog). val_types = int; `sort_array` ascending then `array_distinct` deduplicates; `array_size` extracts the count. This is the count of distinct values (the same as without sorting). The result is invariant under key partitioning. If the input is empty, both sides are 0 — vacuously satisfied.
