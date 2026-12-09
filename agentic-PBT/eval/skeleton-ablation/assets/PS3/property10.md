# P10 — RegrAvgyBoundedByPartitionRegrAvgy

**statement**: `regr_avgy(y, x)` over the whole table lies between the minimum and maximum per-key `regr_avgy(y, x)` values, because the global result is a count-weighted average of the per-group `y` means over non-null `(y, x)` pairs.


**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 on both bounds. Spark `regr_avgy` ignores rows where either argument is null; groups with no valid pairs produce null and should not contribute to the bounds. If all inputs are null, both bounds are null — treat as vacuously satisfied.
