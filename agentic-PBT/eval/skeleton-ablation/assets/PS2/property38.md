# P38 — StringUtf8Crc32Checksum

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF that computes CRC32 via an explicit byte-level polynomial loop, with the built-in `F.crc32(F.encode(col, 'UTF-8'))` yields identical per-row results, because Spark's JVM CRC32 over UTF-8 encoded string bytes and an independent pure-Python byte-level CRC32 implementation agree, including empty strings and multibyte Unicode.

**notes**: Both sides return null when any input is null. Output is exact integer.
