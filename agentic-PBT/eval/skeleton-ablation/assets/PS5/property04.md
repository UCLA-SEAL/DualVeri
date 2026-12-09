# P04 — DropOutputEqualsInputProjection

**statement**: For any upstream Spark workload on arbitrary data, appending `.drop(col)` to the pipeline yields an output where each row is the corresponding input row projected onto the remaining columns — no rows are added, removed, or reordered.

**notes**: Requires Spark ≥ 2.0.
