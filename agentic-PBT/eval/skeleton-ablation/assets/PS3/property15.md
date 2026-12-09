# P15 — SumDistinctNonNegativeGeqPartitionMax

**statement**: For non-negative integer values, `sum_distinct(val)` over the whole table is ≥ the maximum per-key `sum_distinct(val)`, because each partition's distinct non-null value set is a subset of the global distinct non-null value set.


**notes**: The property requires `val ≥ 0` (non-negative integers); generate only non-negative values. Result is an exact integer; no floating-point tolerance needed. Spark `sum_distinct` ignores null values. If all inputs are null, both sides are null — treat as vacuously satisfied.
