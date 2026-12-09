# P43 — IntBoundedTryDivideNullOnZero

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y: None if (y % 1000) == 0 else float(x % 1000000) / float(y % 1000)` with the built-in `F.try_divide(F.pmod(col_a, 1000000), F.pmod(col_b, 1000))` yields identical per-row results, because Spark's safe division nulls out zero divisors and the Python UDF explicitly reproduces that behavior after matching Spark's positive-modulo residue normalization.

**notes**: Both sides return null when any input is null. Output is floating-point; a small tolerance ε may be needed for boundary cases.
