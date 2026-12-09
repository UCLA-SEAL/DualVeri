# P32 — StringSemicolonFieldCountBySplitSize

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.count(';') + 1` with the built-in `F.size(F.split(col, ';', -1))` yields identical per-row results, because Spark regex splitting with a negative limit preserves empty fields, so the array size equals Python's literal semicolon count plus one, for all delimiter-placement patterns.

**notes**: Both sides return null when any input is null. Output is exact integer.
