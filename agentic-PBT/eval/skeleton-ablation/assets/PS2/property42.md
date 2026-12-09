# P42 — IntSignumByThreeWayComparison

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: float((x > 0) - (x < 0))` with the built-in `F.signum(col)` yields identical per-row results, because Spark's `signum` builtin has the same sign boundary behavior as Python's comparison-derived three-way encoding, including zero and extreme integer values.

**notes**: Both sides return null when any input is null. Output is floating-point; a small tolerance ε may be needed for boundary cases.
