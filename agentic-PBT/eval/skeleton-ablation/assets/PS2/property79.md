# P79 — DateAddTwelveMonthsLeapDayClamp

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF (pseudocode: `lambda x: x.replace(year=x.year+1, day=28) if x.month==2 and x.day==29 else x.replace(year=x.year+1)`) with the built-in `F.add_months(col, 12)` yields identical per-row results, because Spark calendar-month arithmetic and Python date replacement agree, including the Feb-29-to-Feb-28 leap-day clamp and the upper date-bound handling.

**notes**: Both sides return null when any input is null. Output is date value; exact match expected.
