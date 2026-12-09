# P39 — IntNullSelectStringByNvl2

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y, z: z if x is None else y` with the built-in `F.nvl2(col_a, col_b, col_c)` yields identical per-row results, because Spark SQL's null-sensitive conditional `nvl2` and an explicit Python None test agree, distinguishing nullness from integer truthiness.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
