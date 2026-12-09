# P81 — ArrayAggCompactDistinctSortedFlattenEqualsGlobalCompactDistinctSorted

**statement**: `sort_array(array_distinct(array_compact(flatten(collect_list(partition_array_agg)))))` equals `sort_array(array_distinct(array_compact(array_agg(val))))` globally, because null removal, deduplication, and canonical ascending sort together produce a deterministic representation of the distinct non-null value set, which is invariant under partitioning and flattening.

**notes**: Exact integer, no floating-point tolerance needed (epsilon = 0 per catalog). val_types = int; `array_compact` removes nulls, `array_distinct` deduplicates, `sort_array` sorts ascending. The result is the sorted list of distinct non-null values, which is the same globally and after flatten. If all inputs are null, both sides are empty arrays — vacuously satisfied.
