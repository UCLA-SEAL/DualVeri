# P94 — ArrayAggShuffleMinFlattenEqualsGlobalShuffleMin

**statement**: `array_min(shuffle(flatten(collect_list(partition_array_agg))))` equals `array_min(shuffle(array_agg(val)))` globally, because `array_min` is order-insensitive and shuffle does not change the multiset; the minimum is invariant under partitioned aggregation and flattening.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. val_types = int; `shuffle` permutes elements but does not change the multiset; `array_min` ignores null. The minimum is the same regardless of element order. If all inputs are null, both sides are null — vacuously satisfied.
