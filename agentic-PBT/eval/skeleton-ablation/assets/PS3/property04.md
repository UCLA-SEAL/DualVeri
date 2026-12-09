# P04 — VarPopGeqPartitionMin

**statement**: `var_pop(val)` over the whole table is ≥ the minimum per-key `var_pop(val)`, because total population variance decomposes into within-partition variance plus a non-negative between-partition term.


**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. Spark `var_pop` ignores null values; groups whose values are all null produce null and should not contribute to the minimum. If all input values are null, both sides are null — treat as vacuously satisfied.
