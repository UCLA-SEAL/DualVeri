# P68 — ArrayAggMinFlattenEqualsGlobalMin

**statement**: `array_min(flatten(collect_list(partition_array_agg)))` equals `array_min(array_agg(val))` globally, because flattening the per-key `array_agg` arrays reconstructs the complete multiset of values, so the minimum is preserved.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. val_types = int; `array_agg` collects values per key including nulls; `array_min` ignores nulls when computing the minimum. The min projection is order-insensitive. If all inputs are null, both sides are null — vacuously satisfied.
