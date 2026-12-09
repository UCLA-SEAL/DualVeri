# P46 — GroupByCountDistinctMatchesInputDistinctValues

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).agg(F.countDistinct(col))` to the pipeline yields one output row per distinct key value, where the field equals the count of distinct non-null values of `col` for rows sharing that key.

**notes**: Null values are excluded from the distinct count. Requires Spark ≥ 2.0.
