# P95 — ArrayAggCompactSortedMaxFlattenEqualsGlobalCompactSortedMax

**statement**: `array_max(array_compact(sort_array(flatten(collect_list(partition_array_agg)))))` equals `array_max(array_compact(sort_array(array_agg(val))))` globally, because null removal and maximum extraction are order-insensitive and invariant under partitioned aggregation and flattening.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. val_types = int; `sort_array` ascending then `array_compact` removes nulls (nulls are last after sort_array, so compact removes trailing nulls), then `array_max` extracts maximum. The maximum non-null value is invariant. If all inputs are null, both sides are null — vacuously satisfied.
