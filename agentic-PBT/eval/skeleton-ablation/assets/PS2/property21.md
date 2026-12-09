# P21 — DateTruncYearByReplace

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.replace(month=1, day=1)` with the built-in `F.trunc(col, 'YEAR')` yields identical per-row results, because Spark's calendar-level YEAR truncation and Python `datetime.date.replace` agree across leap years and boundary dates.

**notes**: Both sides return null when any input is null. Output is date value; exact match expected.
