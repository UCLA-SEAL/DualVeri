# P91 — GlobalAggCountNonNullMatchesInputNonNullMultiplicity

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.count(col))` to the pipeline yields a single output row whose value equals the number of non-null values of `col` across the entire input bag.

**notes**: Null values in the counted column are excluded. Requires Spark ≥ 2.0.
