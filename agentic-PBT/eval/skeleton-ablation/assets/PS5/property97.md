# P97 — GroupByMedianMatchesInputMedian

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).agg(F.median(col))` to the pipeline yields one output row per distinct key value, where the median field equals the median of all non-null values of `col` for rows sharing that key.

**notes**: Returns null for all-null groups. Requires Spark ≥ 3.4.
