# P51 — GlobalAggMaxMatchesInputMaximum

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.max(col))` to the pipeline yields a single output row whose max value equals the largest non-null value of `col` across the entire input bag.

**notes**: Returns null for empty input or all-null column. Requires Spark ≥ 2.0.
