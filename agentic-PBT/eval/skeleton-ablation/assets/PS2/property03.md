# P03 — DateLastDayOfMonthLeapTable

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF that applies an explicit Gregorian leap-year calculation to return the last day of the month, with the built-in `F.last_day(col)` yields identical per-row results, because Spark's calendar-aware `last_day` builtin and an independently implemented Python Gregorian leap-year/month-length calculation agree on all calendar boundaries.

**notes**: Both sides return null when any input is null. Output is date value; exact match expected.
