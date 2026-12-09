# P85 — ArrayAggShuffleFlattenSizeEqualsGlobalShuffleSize

**statement**: `array_size(shuffle(flatten(collect_list(partition_array_agg))))` equals `array_size(shuffle(array_agg(val)))` globally, because shuffle does not change array size, and the total size of elements in per-key arrays equals the global array size after flattening.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 if needed, but this is an integer size check. val_types = int; `shuffle` randomly permutes elements but preserves size; `array_size` extracts the count. The size of the shuffled array equals the size of the original, which equals the total count of values (including nulls) in `array_agg`. If the input is empty, both sides are 0 — vacuously satisfied.
