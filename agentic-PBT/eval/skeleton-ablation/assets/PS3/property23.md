# P23 — ProductPositivePartitionProductsImpliesGlobalPositive

**statement**: If all non-null per-key `product(val)` results are strictly positive, then the global `product(val)` must also be strictly positive, because the global product is the product of per-key products, and a product of positive values is positive.

**notes**: Exact integer logic; no floating-point tolerance needed since the check is a sign comparison. Spark `product` ignores null values and returns null if all values are null. If all per-key products are null, the property is vacuously satisfied. Overflow can cause sign changes, so the test generator should use small integer values.
