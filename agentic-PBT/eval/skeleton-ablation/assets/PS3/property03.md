# P03 — RegrCountGeqPartitionMax

**statement**: `regr_count(y, x)` over the whole table is ≥ the maximum per-key `regr_count(y, x)`, because each key group contributes a disjoint subset of valid non-null `(y, x)` pairs counted globally.


**notes**: `regr_count` ignores rows where either argument is null; only pairs where both `y` and `x` are non-null are counted. Result is an exact integer; no floating-point tolerance needed. If the input is empty, the per-key side is undefined — treat as vacuously satisfied.
