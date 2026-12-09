# P82 — MedianUniformPartitionMediansEqualsGlobal

**statement**: When all non-null per-key `median(val)` results are identical (checked via `array_min` and `array_max` of `collect_list(partition median)` both equaling the same value), the global `median(val)` must equal that common value, because a uniform distribution of medians is preserved by union.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. The uniformity guard checks `array_min == array_max` of the non-null per-key medians; when true, the single distinct median value must equal the global median. Null per-key medians (all-null key groups) are excluded from the uniformity check. If all per-key medians are null, vacuously satisfied.
