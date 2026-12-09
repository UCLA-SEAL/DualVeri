# P48 — IntFirstSevenPosition3ByArrayPosition

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y, z: 1 if x == 7 else (2 if y == 7 else (3 if z == 7 else 0))` with the built-in `F.array_position(F.array(col_a, col_b, col_c), 7)` yields identical per-row results, because Spark SQL array-position search with 1-based/zero-sentinel semantics should agree with a Python tuple scan, including nullable array elements.


**notes**: Both sides return null when any input is null. Output is exact integer.
