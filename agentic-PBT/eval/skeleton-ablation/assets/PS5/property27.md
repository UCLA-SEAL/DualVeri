# P27 — GroupByAvgMatchesInputMean

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).avg(col)` to the pipeline yields one output row per distinct key value, where the average field equals the arithmetic mean of all non-null values of `col` for rows sharing that key.

**notes**: Null values are excluded from the mean computation. Requires Spark ≥ 2.0.
