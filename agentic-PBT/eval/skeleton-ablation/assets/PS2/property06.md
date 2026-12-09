# P06 — StringUtf8HexUpper

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.encode('utf-8').hex().upper()` with the built-in `F.hex(F.encode(col, 'UTF-8'))` yields identical per-row results, because Spark SQL binary/hex encoding and Python's UTF-8 byte encoding plus byte-level hexadecimal formatting produce the same output, including non-ASCII Unicode characters.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
