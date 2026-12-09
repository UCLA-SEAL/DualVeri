# P83 — IntBitwiseNotTwosComplementIdentity

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: -x - 1` with the built-in `F.bitwise_not(col)` yields identical per-row results, because Spark's bit-level two's-complement complement and Python's arithmetic identity `-x - 1` are equivalent, including at signed integer boundaries.

**notes**: Both sides return null when any input is null. Output is exact integer.
