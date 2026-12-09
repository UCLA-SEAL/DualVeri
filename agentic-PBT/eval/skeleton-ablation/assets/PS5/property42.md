# P42 — SelectExprCopiesColumnRowsSuperset

**statement**: For any upstream Spark workload on arbitrary data, appending a `.selectExpr(col, 'col AS copy')` projection to the pipeline yields an output where each row is the corresponding input row with the selected column duplicated under an alias — row count is unchanged.

**notes**: Requires Spark ≥ 2.0.
