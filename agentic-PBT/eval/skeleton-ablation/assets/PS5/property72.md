# P72 — InlineArrayStructRowsFlattenFields

**statement**: For any upstream Spark workload on arbitrary data, appending `inline(array_of_structs_col)` to the pipeline yields an output where each input row with an array of `k` structs becomes `k` output rows — one per struct element — with struct fields promoted to top-level columns and other columns duplicated.

**notes**: Null or empty arrays produce no output rows. Requires Spark ≥ 3.4.
