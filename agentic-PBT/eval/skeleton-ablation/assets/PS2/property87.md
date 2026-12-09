# P87 — IntTripleCsvNullFieldsByToCsvStruct

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y, z: ('' if x is None else str(x)) + ',' + ('' if y is None else str(y)) + ',' + ('' if z is None else str(z))` with the built-in `F.to_csv(F.struct(col_a, col_b, col_c))` yields identical per-row results, because Spark's CSV struct serializer and a hand-written Python field serializer agree on nullable integer fields, using empty tokens for null values.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
