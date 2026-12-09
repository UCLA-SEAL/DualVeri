# P83 — ArrayAggCompactMaxFlattenEqualsGlobalCompactMax

**statement**: `array_max(array_compact(flatten(collect_list(partition_array_agg))))` equals `array_max(array_compact(array_agg(val)))` globally, because null removal and maximum extraction commute with partitioned aggregation and flattening: the maximum non-null element is the same in the full multiset as in the flattened per-key multisets.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. val_types = int; `array_compact` removes nulls before `array_max` extracts the maximum non-null value. The maximum is partition-invariant. If all inputs are null, both sides are null — vacuously satisfied.
