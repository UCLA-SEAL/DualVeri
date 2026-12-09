# P80 — ArrayAggDistinctMinFlattenEqualsGlobalDistinctMin

**statement**: `array_min(array_distinct(flatten(collect_list(partition_array_agg))))` equals `array_min(array_distinct(array_agg(val)))` globally, because the minimum of the distinct value set is preserved by partitioned aggregation and flattening.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. val_types = int; `array_distinct` deduplicates elements, then `array_min` ignores null. The minimum of distinct non-null values equals the overall minimum non-null value. If all inputs are null, both sides are null — vacuously satisfied.
