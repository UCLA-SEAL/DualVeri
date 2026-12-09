# P38 — RegrCountSelfZeroIffPartitionMaxZero

**statement**: `regr_count(val, val)` over the whole table is 0 if and only if the maximum per-key `regr_count(val, val)` is 0, because the global count of non-null (val, val) pairs is zero exactly when every key group has zero such pairs (i.e., all values are null).

**notes**: Exact integer, no floating-point tolerance needed. Spark `regr_count` counts rows where both arguments are non-null; with self-regression `regr_count(val, val)`, this equals the count of non-null values. The per-key max is taken via `array_max`; the property is an iff: global == 0 ↔ max per-key == 0. If the input is empty, both sides are 0 — vacuously satisfied.
