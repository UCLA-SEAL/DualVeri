# P29 — GroupByMaxMatchesInputMaximum

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).max(col)` to the pipeline yields one output row per distinct key value, where the max field equals the largest non-null value of `col` for rows sharing that key.

**notes**: Null values are excluded from the maximum computation. Requires Spark ≥ 2.0.
