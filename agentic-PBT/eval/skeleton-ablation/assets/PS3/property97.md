# P97 — ArrayAggShuffleSortedDistinctSizeFlattenEqualsGlobalShuffleSortedDistinctSize

**statement**: `array_size(array_distinct(sort_array(shuffle(flatten(collect_list(partition_array_agg))))))` equals the same expression on the global `array_agg(val)`, because the distinct element count is invariant under permutation, sorting, deduplication, and partitioned aggregation followed by flattening.

**notes**: Exact integer, no floating-point tolerance needed (epsilon = 0 per catalog). val_types = int; shuffle permutes, sort_array sorts, array_distinct deduplicates — all operations preserve the set of distinct values. The size of that set is partition-invariant. If the input is empty, both sides are 0 — vacuously satisfied.
