# P56 — GlobalAggSumMatchesInputTotal

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.sum(col))` to the pipeline yields a single output row whose sum value equals the total of all non-null values of `col` across the entire input bag.

**notes**: Returns null for empty input or all-null column. Requires Spark ≥ 2.0.
