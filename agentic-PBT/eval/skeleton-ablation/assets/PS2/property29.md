# P29 — DateDayOfYearByTimetuple

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.timetuple().tm_yday` with the built-in `F.dayofyear(col)` yields identical per-row results, because Spark's calendar-aware day-of-year extraction and Python's `date.timetuple().tm_yday` agree across leap years and boundary dates.

**notes**: Both sides return null when any input is null. Output is exact integer.
