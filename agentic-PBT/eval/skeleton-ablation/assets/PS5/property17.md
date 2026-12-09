# P17 — ToDFRenamesColumnsRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.toDF(*new_names)` to the pipeline yields an output bag identical to the input bag after positional column renaming — row values and multiplicities are completely unchanged.

**notes**: Requires Spark ≥ 2.0.
