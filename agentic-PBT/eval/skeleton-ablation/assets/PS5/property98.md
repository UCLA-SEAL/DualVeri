# P98 — GlobalAggSkewnessMatchesInputSkewness

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.skewness(col))` to the pipeline yields a single output row whose value equals the sample skewness of all non-null values of `col` across the entire input bag.

**notes**: Returns null for n < 3 or all-null column. Requires Spark ≥ 2.0.
