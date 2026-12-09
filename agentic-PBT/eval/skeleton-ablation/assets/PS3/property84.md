# P84 — ArrayAggCompactMinFlattenEqualsGlobalCompactMin

**statement**: `array_min(array_compact(flatten(collect_list(partition_array_agg))))` equals `array_min(array_compact(array_agg(val)))` globally, because null removal and minimum extraction commute with partitioned aggregation and flattening: the minimum non-null element is the same in the full multiset as in the flattened per-key multisets.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. val_types = int; `array_compact` removes nulls before `array_min` extracts the minimum non-null value. The minimum is partition-invariant. If all inputs are null, both sides are null — vacuously satisfied.
