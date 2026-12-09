# P27 — StringLPadZeroWidth7Truncate

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.rjust(7, '0')[:7]` with the built-in `F.lpad(col, 7, '0')` yields identical per-row results, because Spark `lpad` combines left-padding with fixed-width truncation, matching Python's `rjust` followed by a slice, including empty, exact-width, over-width, and Unicode strings.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
