# P100 — GroupByVarPopMatchesInputPopulationVariance

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).agg(F.var_pop(col))` to the pipeline yields one output row per distinct key value, where the field equals the population variance of the non-null values of `col` for rows sharing that key, computed as `Σ(xᵢ − x̄)² / n`.

**notes**: Returns null for all-null groups; uses n (not n−1) as the denominator. Requires Spark ≥ 2.0.
