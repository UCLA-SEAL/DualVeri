# P23 — UnpivotRowsFlattenColumns

**statement**: For any upstream Spark workload on arbitrary data, appending `.unpivot(ids, values, variableCol, valueCol)` to the pipeline yields an output where each input row is replaced by exactly one output row per specified value column, carrying the column name in `variableCol` and the cell value in `valueCol`.

**notes**: Requires Spark ≥ 3.4.
