# P24 — GroupBySumMatchesInputTotals

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).sum(col)` to the pipeline yields one output row per distinct key value, where the sum field equals the total of all non-null values of `col` for rows sharing that key in the input bag.

**notes**: Null values in the aggregated column are ignored by Spark's sum. Requires Spark ≥ 2.0.
