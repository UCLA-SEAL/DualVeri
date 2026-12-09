# P88 — IntNonZeroOrNullCount3ByArrayRemove

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y, z: len([v for v in (x, y, z) if v != 0])` with the built-in `F.size(F.array_remove(F.array(col_a, col_b, col_c), 0))` yields identical per-row results, because Spark `array_remove` drops zeros but preserves nulls, matching a Python list-comprehension where `None != 0` so nulls are retained in the count.

**notes**: Both sides return null when any input is null. Output is exact integer.
