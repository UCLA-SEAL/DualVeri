# P16 — CovarPopSelfGeqPartitionMin

**statement**: `covar_pop(val, val)` (i.e., self-covariance, which equals population variance) over the whole table is ≥ the minimum per-key `covar_pop(val, val)`, because the law of total variance prevents global variance from dropping below the smallest non-null within-key variance.


**notes**: Both arguments to `covar_pop` must be the same column. Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. Groups whose values are all null produce null and should not contribute to the minimum. If all inputs are null, both sides are null — treat as vacuously satisfied.
