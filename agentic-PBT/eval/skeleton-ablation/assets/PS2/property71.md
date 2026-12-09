# P71 — IntPmod100HypotDiskPredicate

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y: ((x % 100)**2 + (y % 100)**2) <= 10100` with the built-in `F.hypot(F.pmod(col_a, 100), F.pmod(col_b, 100)) <= 100.5` yields identical per-row results, because Spark's floating-point `hypot` builtin and an exact Python squared-distance test agree over modulo-normalized integers, covering negative modulo, null propagation, and numeric boundaries.

**notes**: Both sides return null when any input is null. Output is boolean.
