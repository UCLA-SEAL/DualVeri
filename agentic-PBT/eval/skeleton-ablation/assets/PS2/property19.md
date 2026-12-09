# P19 — IntGreatestNullSkipping

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y: y if x is None else (x if y is None else (x if x >= y else y))` with the built-in `F.greatest(col_a, col_b)` yields identical per-row results, because Spark `greatest` uses SQL null-skipping semantics, which the Python UDF models explicitly rather than using ordinary Python `max` or null propagation.

**notes**: `greatest` skips nulls and returns null only when all inputs are null; the UDF models this explicitly. Output is exact integer.
