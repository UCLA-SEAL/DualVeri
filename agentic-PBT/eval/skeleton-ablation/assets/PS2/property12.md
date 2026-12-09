# P12 — IntWidthBucket0To100ByTens

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: 0 if x < 0 else (11 if x >= 100 else (x // 10) + 1)` with the built-in `F.width_bucket(col, 0, 100, 10)` yields identical per-row results, because Spark's SQL histogram-bucketing abstraction and an explicit Python boundary classifier agree, including underflow, overflow, 1-based buckets, and the exclusive upper endpoint.

**notes**: Both sides return null when any input is null. Output is exact integer.
