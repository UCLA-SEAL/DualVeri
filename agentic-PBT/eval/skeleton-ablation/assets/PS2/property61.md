# P61 — IntArrayMin3NullSkipping

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF (pseudocode: `lambda x, y, z: None if all(v is None for v in (x,y,z)) else min(v for v in (x,y,z) if v is not None)`) with the built-in `F.array_min(F.array(col_a, col_b, col_c))` yields identical per-row results, because Spark's null-skipping array minimum and an explicit Python non-null filtering minimum agree, including the all-null case.

**notes**: Returns null only when all three inputs are null; individual null elements are skipped by the minimum computation. Output is exact integer.
