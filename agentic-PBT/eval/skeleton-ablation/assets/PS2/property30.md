# P30 — StringUtf8OctetLength

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: len(x.encode('utf-8'))` with the built-in `F.octet_length(col)` yields identical per-row results, because Spark's UTF-8 octet-length builtin and Python's UTF-8 encoder byte count agree, exercising multi-byte Unicode characters.

**notes**: Both sides return null when any input is null. Output is exact integer.
