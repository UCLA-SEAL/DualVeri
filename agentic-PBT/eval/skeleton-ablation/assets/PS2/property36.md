# P36 — IntLow5BitsModulo32ByBitMask

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x % 32` with the built-in `F.expr('(a & 31)')` yields identical per-row results, because Spark two's-complement bit masking by 31 and Python's non-negative modulo 32 are identical even for negative integers (Python modulo is always non-negative).

**notes**: Both sides return null when any input is null. Output is exact integer.
