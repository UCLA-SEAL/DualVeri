# P26 — StringConcatWsDashNullSkipping

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y, z: '-'.join([v for v in (x, y, z) if v is not None])` with the built-in `F.concat_ws('-', col_a, col_b, col_c)` yields identical per-row results, because Spark `concat_ws` null-skipping separator semantics and an explicit Python non-None join agree, including all-null and partial-null inputs.

**notes**: Null inputs are skipped by `concat_ws`; result is an empty string when all inputs are null. Output is string; exact match expected.
