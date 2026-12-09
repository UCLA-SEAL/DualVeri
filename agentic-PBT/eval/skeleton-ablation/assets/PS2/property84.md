# P84 — IntPmod5SequenceCsvByRange

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: ','.join(str(i) for i in range(1, (x % 5) + 2))` with the built-in `F.array_join(F.sequence(1, F.pmod(col, 5) + 1), ',')` yields identical per-row results, because Spark's `sequence` plus `array_join` and Python's `range` plus `str.join` agree, including negative modulo normalization and null propagation.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
