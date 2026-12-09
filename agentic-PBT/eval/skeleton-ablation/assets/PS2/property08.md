# P08 — DateIso8601StringByDateFormat

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.isoformat()` with the built-in `F.date_format(col, 'yyyy-MM-dd')` yields identical per-row results, because Spark's Java-style `date_format` pattern rendering and Python `datetime.date.isoformat()` agree on zero-padded ISO calendar dates.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
