# P50 — GroupBySumDistinctMatchesInputDistinctTotals

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).agg(F.sumDistinct(col))` to the pipeline yields one output row per distinct key value, where the field equals the sum of the distinct non-null values of `col` for rows sharing that key.

**notes**: Null values and duplicate occurrences are excluded from the sum. Requires Spark ≥ 2.0.
