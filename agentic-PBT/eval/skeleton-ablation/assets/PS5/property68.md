# P68 — GroupByCountNonNullMatchesInputNonNullMultiplicity

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).agg(F.count(col))` to the pipeline yields one output row per distinct key value, where the count field equals the number of non-null values of `col` for rows sharing that key.

**notes**: Null values in the counted column are excluded. Requires Spark ≥ 2.0.
