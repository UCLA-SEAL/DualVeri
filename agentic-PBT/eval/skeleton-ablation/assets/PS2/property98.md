# P98 — IntNullValueCount3ByMapFilter

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF (pseudocode: `lambda x, y, z: None if x is None else (y is None) + (z is None)`) with the built-in `F.size(F.map_filter(F.create_map('a', col_a, 'b', col_b, 'c', col_c), lambda k, v: v.isNull()))` yields identical per-row results, because Spark's higher-order map filtering with nullable values and explicit Python None counting agree on counting null values in a three-key map.

**notes**: Both sides return null when any input is null. Output is exact integer.
