# P99 — GlobalAggKurtosisMatchesInputKurtosis

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.kurtosis(col))` to the pipeline yields a single output row whose value equals the sample excess kurtosis of all non-null values of `col` across the entire input bag.

**notes**: Returns null for n < 4 or all-null column. Requires Spark ≥ 2.0.
