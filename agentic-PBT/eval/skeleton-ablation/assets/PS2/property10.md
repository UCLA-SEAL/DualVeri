# P10 — DateNextMondayByOrdinal

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.fromordinal(x.toordinal() + (((0 - x.weekday()) % 7) or 7))` with the built-in `F.next_day(col, 'Mon')` yields identical per-row results, because Spark's calendar-aware `next_day` builtin and a Python ordinal/weekday calculation agree, including the subtle rule that a Monday input must advance a full seven days.

**notes**: Both sides return null when any input is null. Output is date value; exact match expected.
