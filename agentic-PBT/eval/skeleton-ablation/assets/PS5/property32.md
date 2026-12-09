# P32 — WithMetadataRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.withMetadata(col, metadata)` to the pipeline yields an output bag identical to the input bag — metadata updates apply only to column schema annotations and never alter row values or multiplicities.

**notes**: Requires Spark ≥ 3.3.
