# P54 — IntPmod65536HexByConv

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: format(x % 65536, 'x')` with the built-in `F.lower(F.conv(F.pmod(col, 65536), 10, 16))` yields identical per-row results, because Spark SQL arbitrary-radix conversion and Python's hexadecimal integer formatter agree after non-negative modular normalization, including negative integers.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
