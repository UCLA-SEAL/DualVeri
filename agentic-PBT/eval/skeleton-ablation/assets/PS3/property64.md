# P64 — ProductOneIfPartitionProductsAllOne

**statement**: If all non-null per-key `product(val)` results equal 1 (checked via `array_min` and `array_max` of `array_compact` of per-key products both equaling 1), then the global `product(val)` must also equal 1, because the global product is the product of per-key products, and a product of 1s is 1.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 on the equality check. The guard condition is that the compact array of per-key products is non-empty (some partitions are defined), and both `array_min` and `array_max` of those results equal 1.0. If any per-key product is null (all-null group), those groups contribute no factor. If all per-key products are null, vacuously satisfied.
