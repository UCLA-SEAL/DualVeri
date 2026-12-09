# P61 — GroupByCollectListMatchesInputValues

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).agg(F.collect_list(col))` to the pipeline yields one output row per distinct key value, where the list field contains exactly the values of `col` for rows sharing that key (order may vary).

**notes**: `collect_list` includes null values in the resulting array; nulls are not filtered out. Requires Spark ≥ 2.0.
