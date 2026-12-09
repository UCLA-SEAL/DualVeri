# P70 — ArrayAggCompactFlattenSizeEqualsGlobalCompactSize

**statement**: `array_size(array_compact(flatten(collect_list(partition_array_agg))))` equals `array_size(array_compact(array_agg(val)))` globally, because flattening per-key arrays and removing nulls yields the same non-null element count as removing nulls from the global array.

**notes**: Exact integer, no floating-point tolerance needed (epsilon = 0 per catalog). val_types = int; `array_compact` removes null elements; the count of non-null elements is the same in the global multiset as in the flattened per-key multiset. This is a size-only check, avoiding array ordering nondeterminism. If all inputs are null, both sides are 0 — vacuously satisfied.
