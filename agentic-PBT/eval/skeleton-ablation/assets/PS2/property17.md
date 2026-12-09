# P17 — DateQuarterByMonthArithmetic

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: ((x.month - 1) // 3) + 1` with the built-in `F.quarter(col)` yields identical per-row results, because Spark's date-quarter extractor and an explicit Python datetime month-bucket calculation agree across all calendar boundaries.

**notes**: Both sides return null when any input is null. Output is exact integer.
