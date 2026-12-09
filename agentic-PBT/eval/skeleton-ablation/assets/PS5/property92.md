# P92 — GroupByBoolAndMatchesInputConjunction

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).agg(F.bool_and(col))` to the pipeline yields one output row per distinct key value, where the field equals the logical AND of all non-null boolean values of `col` for rows sharing that key.

**notes**: Returns null for all-null groups; null values are excluded from the conjunction. Requires Spark ≥ 3.5.
