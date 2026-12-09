# P47 — StringEltOneBasedChoice3

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y, z, w: None if x is None or x < 1 or x > 3 else (y, z, w)[x - 1]` with the built-in `F.elt(col_a, col_b, col_c, col_d)` yields identical per-row results, because Spark's variadic one-based SQL selection semantics and an explicit Python guarded tuple-choice implementation should agree, including out-of-range and selected-null behavior.


**notes**: Both sides return null when any input is null. Output is string; exact match expected.
