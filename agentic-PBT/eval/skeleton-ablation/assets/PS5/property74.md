# P74 — CrosstabCountsMatchInputPairMultiplicity

**statement**: For any upstream Spark workload on arbitrary data, calling `.stat.crosstab(col1, col2)` on the pipeline yields an output table where each cell value equals the number of input rows with the corresponding (col1_value, col2_value) pair.

**notes**: Requires Spark ≥ 2.0.
