# P79 — ArrayAggDistinctMaxFlattenEqualsGlobalDistinctMax

**statement**: `array_max(array_distinct(flatten(collect_list(partition_array_agg))))` equals `array_max(array_distinct(array_agg(val)))` globally, because the maximum of the distinct value set (including null) is preserved by partitioned aggregation and flattening.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. val_types = int; `array_distinct` keeps unique elements (null is treated as a distinct value in Spark), then `array_max` ignores null. The maximum of distinct non-null values equals the overall maximum non-null value. If all inputs are null, both sides are null — vacuously satisfied.
