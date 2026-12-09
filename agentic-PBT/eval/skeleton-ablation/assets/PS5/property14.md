# P14 — FillNaRowsNullReplaced

**statement**: For any upstream Spark workload on arbitrary data, appending `.fillna(value, subset)` to the pipeline yields an output where each row is identical to the corresponding input row except that null values in the specified columns are replaced by the fill value — row count and non-null cells are unchanged.

**notes**: Requires Spark ≥ 2.0.
