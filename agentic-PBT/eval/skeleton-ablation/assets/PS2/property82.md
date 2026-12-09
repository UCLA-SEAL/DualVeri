# P82 — IntCeilDivBySeven

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: -((-x) // 7)` with the built-in `F.ceil(col / 7)` yields identical per-row results, because Spark SQL numeric ceiling over division and Python's floor-division identity for ceiling division agree, especially for negative values.

**notes**: Both sides return null when any input is null. Output is exact integer.
