# P20 — StringFirstUtf8ByteByAscii

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: 0 if x == '' else x.encode('utf-8')[0]` with the built-in `F.ascii(col)` yields identical per-row results, because Spark `ascii` returns the first UTF-8 byte, matching a Python explicit UTF-8 encoding and byte indexing, including empty strings and non-ASCII characters.

**notes**: Both sides return null when any input is null. Output is exact integer.
