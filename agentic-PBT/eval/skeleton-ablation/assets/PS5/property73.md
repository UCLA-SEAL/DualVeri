# P73 — GlobalAggCountDistinctMatchesInputDistinctValues

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.countDistinct(col))` to the pipeline yields a single output row whose value equals the number of distinct non-null values of `col` across the entire input bag.

**notes**: Null values are excluded from the distinct count. Requires Spark ≥ 2.0.
