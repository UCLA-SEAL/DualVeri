# P52 — GlobalAggMinMatchesInputMinimum

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.min(col))` to the pipeline yields a single output row whose min value equals the smallest non-null value of `col` across the entire input bag.

**notes**: Returns null for empty input or all-null column. Requires Spark ≥ 2.0.
