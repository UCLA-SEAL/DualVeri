# P09 — WithColumnAddsColumnRowsSuperset

**statement**: For any upstream Spark workload on arbitrary data, appending `.withColumn(name, expr)` to the pipeline yields an output such that projecting the output back to the original columns recovers the input bag exactly — each input row is preserved with a new or replaced column appended.

**notes**: Requires Spark ≥ 2.0.
