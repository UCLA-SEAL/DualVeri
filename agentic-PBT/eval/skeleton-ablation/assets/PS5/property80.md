# P80 — ToSchemaRowsNameAlignedProjectionNullExtended

**statement**: For any upstream Spark workload on arbitrary data, appending `.to(target_schema)` to the pipeline yields an output where each row is the corresponding input row reconciled to the target schema by column name — columns present in the target but absent in the input are filled with null, and extra input columns are dropped.

**notes**: Requires Spark ≥ 3.4.
