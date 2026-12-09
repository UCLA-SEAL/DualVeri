# P66 — ArrayAggSizeFlattenEqualsGlobalSize

**statement**: `array_size(flatten(collect_list(partition_array_agg)))` equals `array_size(array_agg(val))` globally, because per-key `array_agg` arrays, when flattened, contain exactly the same elements (including nulls) as the global `array_agg`, so their sizes are equal.

**notes**: Exact integer, no floating-point tolerance needed (epsilon = 0 per catalog). val_types = int; `array_agg` collects values into an array per key including nulls. The size projection is order-insensitive and avoids nondeterminism in array element ordering. If the input is empty, both sides are empty arrays of size 0 — vacuously satisfied.
