# P99 — ArrayAggShuffleDistinctMaxFlattenEqualsGlobalShuffleDistinctMax

**statement**: `array_max(array_distinct(shuffle(flatten(collect_list(partition_array_agg)))))` equals `array_max(array_distinct(shuffle(array_agg(val))))` globally, because shuffle and deduplication together do not change the set of values, and the maximum of that set is invariant under partitioned aggregation and flattening.

**notes**: Exact integer, no floating-point tolerance needed (epsilon = 0 per catalog). val_types = int; shuffle permutes elements, array_distinct deduplicates (order after shuffle doesn't affect which elements survive distinct), array_max extracts the maximum non-null value. The result is the same as `max(val)` globally. If all inputs are null, both sides are null — vacuously satisfied.
