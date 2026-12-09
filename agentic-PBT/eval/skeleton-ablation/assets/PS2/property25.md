# P25 — IntSignedZeroPadWidth8Format

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: format(x, '08d')` with the built-in `F.format_string('%08d', col)` yields identical per-row results, because Spark's Java-style `format_string` decimal formatter and Python's format mini-language agree, including sign placement and leading-zero behavior.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
