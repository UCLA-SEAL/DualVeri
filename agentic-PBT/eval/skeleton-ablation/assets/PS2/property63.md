# P63 — IntSecondNonNull3ByArrayCompact

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF (pseudocode: `lambda x, y, z: xs[1] if len(xs := [v for v in (x,y,z) if v is not None]) >= 2 else None`) with the built-in `F.try_element_at(F.array_compact(F.array(col_a, col_b, col_c)), 2)` yields identical per-row results, because Spark's null-compaction plus tolerant 1-based indexing and a Python null-filtering list with 0-based indexing agree on the second non-null element.

**notes**: Both sides return null when any input is null. Output is exact integer.
