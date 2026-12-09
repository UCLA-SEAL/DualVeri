# P31 — GroupByMinMatchesInputMinimum

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).min(col)` to the pipeline yields one output row per distinct key value, where the min field equals the smallest non-null value of `col` for rows sharing that key.

**notes**: Null values are excluded from the minimum computation. Requires Spark ≥ 2.0.
