# P16 — StringOverlayFixedSlice

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x[:1] + 'XY' + x[4:]` with the built-in `F.overlay(col, 'XY', 2, 3)` yields identical per-row results, because Spark's 1-based SQL overlay replacement semantics and an equivalent Python 0-based slice reconstruction agree, including short-string and Unicode boundary cases.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
