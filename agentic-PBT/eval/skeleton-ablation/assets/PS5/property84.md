# P84 — GlobalAggCollectSetMatchesInputDistinctValues

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.collect_set(col))` to the pipeline yields a single output row whose array field contains exactly the distinct non-null values of `col` from the entire input bag.

**notes**: Null values are excluded; element order within the set may vary. Requires Spark ≥ 2.0.
