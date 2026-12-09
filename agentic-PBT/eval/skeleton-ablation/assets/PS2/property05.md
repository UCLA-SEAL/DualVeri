# P05 — IntLongBinTwosComplement

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: bin(x)[2:] if x >= 0 else bin(x + (1 << 64))[2:]` with the built-in `F.bin(col)` yields identical per-row results, because Spark SQL `bin` renders signed longs using two's-complement binary strings, and the UDF explicitly models this 64-bit negative-integer convention to match it.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
