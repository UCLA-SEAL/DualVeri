# P41 — ProductNullIffPartitionProductsAllNull

**statement**: `product(val)` over the whole table is null if and only if `array_size(array_compact(collect_list(partition_product)))` is 0 (every per-key `product(val)` is null), because the global product is null exactly when all values across all key groups are null.

**notes**: This is a definedness-only iff check. Spark `product` ignores null values and returns null when all values in a group are null. Global null iff all per-key products null. If the input is empty, both sides are null — vacuously satisfied.
