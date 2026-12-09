# P76 — ArrayAggSortedMaxFlattenEqualsGlobalSortedMax

**statement**: `array_max(sort_array(flatten(collect_list(partition_array_agg))))` equals `array_max(sort_array(array_agg(val)))` globally, because the maximum of an integer array is invariant under sorting and under partitioned aggregation followed by flattening.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. val_types = int; `sort_array` followed by `array_max` extracts the maximum; since `array_max` is order-insensitive, the result depends only on the multiset of values, which is preserved by flatten. If all inputs are null, both sides are null — vacuously satisfied.
