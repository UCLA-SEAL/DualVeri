# P73 — StringSha256Utf8HexBySha2

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: hashlib.sha256(x.encode('utf-8')).hexdigest()` with the built-in `F.sha2(F.encode(col, 'UTF-8'), 256)` yields identical per-row results, because Spark's UTF-8 byte encoding and SHA-256 SQL digest and Python's UTF-8 encoder with `hashlib` agree on cross-runtime byte-level string semantics.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
