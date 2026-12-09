# P10 — ExplodeArrayRowsFlatten

**statement**: For any upstream Spark workload on arbitrary data, appending `explode(array_col)` to the pipeline yields an output where each input row with an array of length `k` is replaced by exactly `k` output rows — one per array element — with all other columns duplicated; null or empty arrays produce no output rows.

**notes**: Requires Spark ≥ 2.0.
