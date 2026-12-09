# P13 — DateIsoWeekOfYearByIsocalendar

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.isocalendar()[1]` with the built-in `F.weekofyear(col)` yields identical per-row results, because Spark's SQL ISO week calculation and Python's `date.isocalendar()` agree on year-boundary and leap-year rules.

**notes**: Both sides return null when any input is null. Output is exact integer.
