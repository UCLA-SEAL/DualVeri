# P90 — GlobalAggProductMatchesInputProduct

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.product(col))` to the pipeline yields a single output row whose value equals the multiplicative product of all non-null values of `col` across the entire input bag.

**notes**: Returns null for empty input or all-null column. Requires Spark ≥ 3.2.
