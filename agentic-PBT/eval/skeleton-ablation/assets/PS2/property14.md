# P14 — IntFactorialSparkNullRange

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF that returns factorial via an explicit 0–20 lookup table and null for inputs outside that range, with the built-in `F.factorial(col)` yields identical per-row results, because Spark's `factorial` builtin and the Python lookup table encode the same bounded combinatorial function with null-on-invalid-domain semantics.

**notes**: Both sides return null when any input is null. Output is exact integer.
