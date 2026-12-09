# P69 — ArrayAggDistinctSizeFlattenEqualsGlobalDistinctSize

**statement**: `array_size(array_distinct(flatten(collect_list(partition_array_agg))))` equals `array_size(array_distinct(array_agg(val)))` globally, because flattening and deduplicating per-key arrays yields the same distinct elements as deduplicating the global array.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 if needed, but this is an integer size check. val_types = int; `array_distinct` keeps the first occurrence; the distinct set is the same regardless of how elements are partitioned across keys. The size of the distinct set is a scalar invariant. If the input is empty, both sides are 0 or 1 (null counts as a distinct element in Spark `array_distinct`).
