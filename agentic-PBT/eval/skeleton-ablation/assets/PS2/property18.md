# P18 — DateDaysBetweenByDateSubtraction

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y: (y - x).days` with the built-in `F.datediff(col_b, col_a)` yields identical per-row results, because Spark SQL calendar-day difference and Python `datetime.date` subtraction agree, including signed intervals and leap-year boundaries.

**notes**: Both sides return null when any input is null. Output is exact integer.
