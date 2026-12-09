# P93 — StringArrayRepeatJoinNullElement

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda s, x: '|'.join(['<NULL>' if s is None else s] * (x % 5))` with the built-in `F.array_join(F.array_repeat(col_a, F.pmod(col_b, 5)), '|', '<NULL>')` yields identical per-row results, because Spark collection/null-element semantics and Python list repetition plus string joining should agree, especially for null elements versus null repeat counts.


**notes**: Both sides return null when any input is null. Output is string; exact match expected.
