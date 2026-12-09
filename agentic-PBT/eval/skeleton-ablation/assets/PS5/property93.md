# P93 — GroupByBoolOrMatchesInputDisjunction

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).agg(F.bool_or(col))` to the pipeline yields one output row per distinct key value, where the field equals the logical OR of all non-null boolean values of `col` for rows sharing that key.

**notes**: Returns null for all-null groups; null values are excluded from the disjunction. Requires Spark ≥ 3.5.
