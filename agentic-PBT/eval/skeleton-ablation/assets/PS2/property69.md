# P69 — StringUtf8Base64

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: base64.b64encode(x.encode('utf-8')).decode('ascii')` with the built-in `F.base64(F.encode(col, 'UTF-8'))` yields identical per-row results, because Spark's binary Base64 encoding of JVM UTF-8 bytes and Python's UTF-8 byte encoding plus Base64 padding agree, including empty and non-ASCII strings.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
