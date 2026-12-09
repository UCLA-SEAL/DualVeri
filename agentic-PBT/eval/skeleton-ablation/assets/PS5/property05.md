# P05 — WithColumnRenamedRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.withColumnRenamed(old, new)` to the pipeline yields an output bag identical to the input bag except that the renamed column carries its new label — row values and multiplicities are completely unchanged.

**notes**: Requires Spark ≥ 2.0.
