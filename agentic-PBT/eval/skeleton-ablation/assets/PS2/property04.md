# P04 — IntLowByteBitCount

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: (x % 256).bit_count()` with the built-in `F.bit_count(F.pmod(col, 256))` yields identical per-row results, because Spark's fixed-width `bit_count` agrees with Python's arbitrary-precision `int.bit_count` after both sides are normalized through the same non-negative low-byte remainder.

**notes**: Both sides return null when any input is null. Output is exact integer.
