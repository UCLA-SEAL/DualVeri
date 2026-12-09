# P83 — GlobalAggCollectListMatchesInputValues

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.collect_list(col))` to the pipeline yields a single output row whose array field contains exactly the values of `col` from the entire input bag (order may vary).

**notes**: `collect_list` includes null values in the resulting array; nulls are not filtered out. Requires Spark ≥ 2.0.
