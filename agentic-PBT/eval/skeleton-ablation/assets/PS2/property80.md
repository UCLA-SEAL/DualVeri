# P80 — IntUnsignedRightShiftOneByTwosComplement

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: (x % (1 << 64)) >> 1` with the built-in `F.shiftrightunsigned(col, 1)` yields identical per-row results, because Spark/JVM unsigned right shift on signed 64-bit longs should match a Python two's-complement modulo interpretation for negative values.


**notes**: Both sides return null when any input is null. Output is exact integer.
