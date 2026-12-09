# P68 — IntPmodMillionIntegerSqrtBySqrtFloor

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: int((x % 1000000) ** 0.5)` with the built-in `F.floor(F.sqrt(F.pmod(col, 1000000)))` yields identical per-row results, because Spark's floating `sqrt`/`floor` pipeline and Python's modular integer square-root idiom agree, including negative modular normalization and perfect-square boundaries.

**notes**: Both sides return null when any input is null. Output is exact integer.
