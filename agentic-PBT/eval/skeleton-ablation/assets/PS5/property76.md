# P76 — InlineOuterArrayStructRowsFlattenFieldsPreserveNullEmpty

**statement**: For any upstream Spark workload on arbitrary data, appending `inline_outer(array_of_structs_col)` to the pipeline yields an output where each input row with a non-empty array of `k` structs becomes `k` output rows with struct fields promoted to columns, and each input row with a null or empty array becomes exactly one output row with all struct fields set to null.

**notes**: Requires Spark ≥ 3.4.
