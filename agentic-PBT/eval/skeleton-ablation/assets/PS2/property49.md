# P49 — IntArrayOverlap2NullAware

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF that implements null-aware three-valued array overlap, with the built-in `F.arrays_overlap(F.array(col_a, col_b), F.array(col_c, col_d))` yields identical per-row results, because Spark's nullable array-overlap semantics and an explicit Python three-valued intersection algorithm agree, including the non-obvious null behavior.

**notes**: Output follows three-valued logic: True if overlap found, False if no overlap and no null elements, null if no overlap but null elements present. Output is boolean.
