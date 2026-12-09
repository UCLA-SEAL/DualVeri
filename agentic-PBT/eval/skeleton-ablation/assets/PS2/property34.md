# P34 — IntPmodMillionFloorLog2ByBitLength

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: ((x % 1000000) + 1).bit_length() - 1` with the built-in `F.floor(F.log2(F.pmod(col, 1000000) + 1))` yields identical per-row results, because Spark's bounded floating-point log₂/floor pipeline and Python's exact integer `bit_length` semantics agree after positive modulo normalization.

**notes**: Both sides return null when any input is null. Output is exact integer.
