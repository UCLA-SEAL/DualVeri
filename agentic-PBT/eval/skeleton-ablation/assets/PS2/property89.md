# P89 — StringAsciiEncodeReplaceRoundTrip

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.encode('ascii', 'replace').decode('ascii')` with the built-in `F.decode(F.encode(col, 'US-ASCII'), 'US-ASCII')` yields identical per-row results, because Spark's JVM US-ASCII encode/decode replacement semantics and Python's `ascii` encode with `errors='replace'` agree, including mixed Unicode input.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
