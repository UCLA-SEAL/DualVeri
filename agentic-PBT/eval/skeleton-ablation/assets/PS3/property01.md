# P01 — CountDistinctGeqPartitionMax

**statement**: `count_distinct(val)` over the whole table is ≥ the maximum per-key `count_distinct(val)`, because each key group's distinct non-null values are a subset of the global distinct values.


**notes**: Spark `count_distinct` ignores nulls; the subset argument still holds with nulls present. Result is an exact integer; no floating-point tolerance needed. If the input is empty, the per-key side is undefined — treat as vacuously satisfied.
