# P01 — DateDayOfWeekIsoRemap

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: (x.isoweekday() % 7) + 1` with the built-in `F.dayofweek(col)` yields identical per-row results, because Spark's Sunday-based weekday encoding (Sun=1…Sat=7) matches Python's ISO weekday convention under the remapping `(isoweekday() % 7) + 1`.

**notes**: Both sides return null when any input is null. Output is exact integer.
