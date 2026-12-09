# P40 — StringUrlEncodeUtf8Form

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: urllib.parse.quote_plus(x, safe='*-._').replace('~', '%7E')` with the built-in `F.url_encode(col)` yields identical per-row results, because Spark's URL form encoder and Python's URL quoting machinery agree on UTF-8 percent encoding after accounting for Java/Python safe-character differences.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
