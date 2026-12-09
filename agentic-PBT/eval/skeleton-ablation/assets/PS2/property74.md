# P74 — IntArrayExcept2Cardinality

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF (pseudocode: `lambda a, b, c, d: len({v for v in (a,b) if v not in (c,d)}`, with additional null-aware logic) with the built-in `F.size(F.array_except(F.array(col_a, col_b), F.array(col_c, col_d)))` yields identical per-row results, because Spark array set-difference semantics and an explicit Python distinct-left-minus-right model agree, including the treatment of nulls as array elements.

**notes**: Both sides return null when any input is null. Output is exact integer.
