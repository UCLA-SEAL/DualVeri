# P52 — IntPositiveCount3ByArrayFilter

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y, z: sum(1 for v in (x, y, z) if v is not None and v > 0)` with the built-in `F.size(F.filter(F.array(col_a, col_b, col_c), lambda x: x > 0))` yields identical per-row results, because Spark's higher-order array filtering and an explicit Python null-aware positive-counting UDF agree, including the treatment of null predicate results.

**notes**: Both sides return null when any input is null. Output is exact integer.
