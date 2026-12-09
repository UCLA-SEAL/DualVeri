# P37 — IntDistinctCount3ByArrayDistinct

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y, z: len({x, y, z})` with the built-in `F.size(F.array_distinct(F.array(col_a, col_b, col_c)))` yields identical per-row results, because Spark array distinct-cardinality and Python set cardinality agree, with null treated as a distinct value on both sides.

**notes**: Both sides return null when any input is null. Output is exact integer.
