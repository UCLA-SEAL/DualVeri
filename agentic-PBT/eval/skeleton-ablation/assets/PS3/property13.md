# P13 — RegrSyyGeqPartitionMax

**statement**: `regr_syy(y, x)` over the whole table is ≥ the maximum per-key `regr_syy(y, x)`, because adding more valid `(y, x)` pairs cannot decrease the corrected sum of squares for `y` below that of any subset.


**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. Spark `regr_syy` ignores rows where either argument is null; groups with no valid pairs produce null and should not contribute to the maximum. If all inputs are null, both sides are null — treat as vacuously satisfied.
