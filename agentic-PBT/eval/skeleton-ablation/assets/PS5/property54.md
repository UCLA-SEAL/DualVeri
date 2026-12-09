# P54 — GlobalAggAvgMatchesInputMean

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.avg(col))` to the pipeline yields a single output row whose avg value equals the arithmetic mean of all non-null values of `col` across the entire input bag.

**notes**: Returns null for empty input or all-null column. Requires Spark ≥ 2.0.
