# P94 — DateWeekStartMondayByWeekdayDateSub

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.fromordinal(x.toordinal() - x.weekday())` with the built-in `F.date_sub(col, F.weekday(col))` yields identical per-row results, because Spark date arithmetic plus Monday-based weekday numbering and Python ordinal date arithmetic agree on finding the start of the ISO week.

**notes**: Both sides return null when any input is null. Output is date value; exact match expected.
