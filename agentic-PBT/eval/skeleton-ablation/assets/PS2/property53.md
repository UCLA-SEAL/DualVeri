# P53 — StringRepeatPmod6ByPythonMultiply

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y: x * (y % 6)` with the built-in `F.repeat(col_a, F.pmod(col_b, 6))` yields identical per-row results, because Spark's `repeat` plus positive modulo and Python's string multiplication plus Euclidean modulo agree, including negative counts, empty strings, and Unicode content.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
