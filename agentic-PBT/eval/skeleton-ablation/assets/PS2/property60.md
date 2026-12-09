# P60 — DateAddSeventeenDaysByOrdinalBounded

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.fromordinal(x.toordinal() + 17) if x.toordinal() <= 3652042 else None` with the built-in `F.date_add(col, 17)` yields identical per-row results, because Spark SQL date arithmetic and Python ordinal calendar arithmetic agree across leap years and month/year rollovers, with explicit boundary handling for dates near the maximum.

**notes**: Both sides return null when any input is null. Output is date value; exact match expected.
