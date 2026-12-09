# P92 — ArrayAggCompactSortedSizeFlattenEqualsGlobalCompactSortedSize

**statement**: `array_size(sort_array(array_compact(flatten(collect_list(partition_array_agg)))))` equals `array_size(sort_array(array_compact(array_agg(val))))` globally, because null removal preserves non-null count and sorting does not change size; the non-null count is invariant under partitioned aggregation and flattening.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 if needed, but this is an integer size check. val_types = int; `array_compact` removes nulls, `sort_array` sorts, `array_size` extracts size. The non-null count is the same globally as after flatten. If all inputs are null, both sides are 0 — vacuously satisfied.
