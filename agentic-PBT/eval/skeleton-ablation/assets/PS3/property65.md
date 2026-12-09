# P65 — AvgUniformPartitionAvgsEqualsGlobal

**statement**: When all non-null per-key `avg(val)` results are identical (i.e., `array_distinct(array_compact(collect_list(partition_avgs)))` has size 1), the global `avg(val)` must equal that common value, because a weighted average of equal values equals those values.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. The uniformity guard checks that the distinct compact array of per-key averages has exactly one element. The global average is then compared to that single value. Null per-key averages (all-null groups) are removed by `array_compact` before the distinctness check. If all per-key averages are null, vacuously satisfied.
