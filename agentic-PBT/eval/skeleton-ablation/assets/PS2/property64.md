# P64 — StringSqlQuoteBackslashApostrophe

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: "'" + x.replace('\\', '\\\\').replace("'", "\\'") + "'"` with the built-in `F.quote(col)` yields identical per-row results, because Spark's SQL literal quoting builtin and a Python string-escaping implementation agree on apostrophe and backslash edge cases.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
