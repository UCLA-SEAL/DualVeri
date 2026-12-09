# P22 — IntNullSafeEquality

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y: True if x is None and y is None else (False if x is None or y is None else x == y)` with the built-in `F.equal_null(col_a, col_b)` yields identical per-row results, because Spark SQL null-safe equality and this Python None-comparison match: both nulls yield True, one null yields False, otherwise standard equality.

**notes**: `equal_null` never propagates null — it always returns a non-null boolean (True when both are null, False when exactly one is null). Output is boolean.
