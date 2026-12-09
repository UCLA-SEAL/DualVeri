# P72 — ArrayAggCompactDistinctSizeFlattenEqualsGlobalCompactDistinctSize

**statement**: `array_size(array_distinct(array_compact(flatten(collect_list(partition_array_agg)))))` equals `array_size(array_distinct(array_compact(array_agg(val))))` globally, because null removal and deduplication are invariant under partitioning and flattening, so the count of distinct non-null values is preserved.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 if needed, but this is an integer size check. val_types = int; `array_compact` removes nulls first, then `array_distinct` deduplicates, leaving the set of distinct non-null values. The size of this set is partition-invariant. If all inputs are null, both sides are 0 — vacuously satisfied.
