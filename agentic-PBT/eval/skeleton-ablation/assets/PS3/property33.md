# P33 — CountIfPositiveZeroIffPartitionMaxZero

**statement**: `count_if(val > 0)` over the whole table is 0 if and only if the maximum per-key `count_if(val > 0)` is 0 (or all per-key results are absent), because the global count is zero exactly when every key group contains no positive values.

**notes**: Exact integer, no floating-point tolerance needed. Spark `count_if` counts rows where the condition is `TRUE`; null conditions are treated as `FALSE`. Empty-array edge case: if there are no key groups (empty input), treat the per-key max as 0. The iff direction means both `(global == 0) ↔ (max per-key == 0)` must hold. If the input is empty, both sides are 0 — vacuously satisfied.
