# P46 — StringArrayJoinPipeNullReplacement

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y, z: '|'.join([x if x is not None else '<NULL>', y if y is not None else '<NULL>', z if z is not None else '<NULL>'])` with the built-in `F.array_join(F.array(col_a, col_b, col_c), '|', '<NULL>')` yields identical per-row results, because Spark `array_join`'s per-element null replacement and delimiter-preserving behavior matches Python's explicit None-to-token normalization followed by `str.join`.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
