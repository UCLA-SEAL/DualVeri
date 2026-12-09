# P58 — PosexplodeArrayRowsFlattenWithPosition

**statement**: For any upstream Spark workload on arbitrary data, appending `posexplode(array_col)` to the pipeline yields an output where each input row with an array of length `k` becomes `k` output rows — one per element — each carrying its zero-based position index and element value alongside duplicated non-array columns.

**notes**: Null or empty arrays produce no output rows. Requires Spark ≥ 2.1.
