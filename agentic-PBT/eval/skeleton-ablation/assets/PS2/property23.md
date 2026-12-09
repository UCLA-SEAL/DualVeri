# P23 — DateUnixEpochDayByOrdinal

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.toordinal() - 719163` with the built-in `F.unix_date(col)` yields identical per-row results, because Spark's epoch-day date encoding and Python's ordinal calendar representation agree, with the fixed offset 719163 bridging Python's ordinal epoch (Jan 1, year 1) to the Unix epoch.

**notes**: Both sides return null when any input is null. Output is exact integer.
