# P64 — GroupByCollectSetMatchesInputDistinctValues

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).agg(F.collect_set(col))` to the pipeline yields one output row per distinct key value, where the set field contains exactly the distinct non-null values of `col` for rows sharing that key.

**notes**: Null values are excluded; element order within the set may vary. Requires Spark ≥ 2.0.
