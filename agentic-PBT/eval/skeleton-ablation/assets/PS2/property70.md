# P70 — IntPrintableAsciiChrByPmod

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: chr((x % 95) + 32)` with the built-in `F.chr(F.pmod(col, 95) + 32)` yields identical per-row results, because Spark SQL character construction and Python codepoint construction agree after reconciling Spark's `pmod` with Python's non-negative modulo over a bounded printable ASCII range.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
