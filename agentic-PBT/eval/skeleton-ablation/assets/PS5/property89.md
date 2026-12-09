# P89 — GroupByProductMatchesInputProduct

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).agg(F.product(col))` to the pipeline yields one output row per distinct key value, where the product field equals the multiplicative product of all non-null values of `col` for rows sharing that key.

**notes**: Null values are excluded from the product; returns null for all-null groups. Requires Spark ≥ 3.2.
