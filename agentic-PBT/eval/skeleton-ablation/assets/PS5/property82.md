# P82 — GlobalAggMedianMatchesInputMedian

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.median(col))` to the pipeline yields a single output row whose median value equals the median of all non-null values of `col` across the entire input bag.

**notes**: Returns null for empty input or all-null column. Requires Spark ≥ 3.4.
