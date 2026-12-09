# P28 — IntPmod100000BankersRoundTens

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: round(x % 100000, -1)` with the built-in `F.bround(F.pmod(col, 100000), -1)` yields identical per-row results, because Spark's HALF_EVEN `bround` after positive modulo normalization and Python's `round(..., -1)` apply the same banker's-rounding rule.

**notes**: Both sides return null when any input is null. Output is exact integer.
