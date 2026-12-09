# P65 — GroupByVarianceMatchesInputSampleVariance

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).agg(F.variance(col))` to the pipeline yields one output row per distinct key value, where the variance field equals the sample variance of the non-null values of `col` for rows sharing that key, computed as `Σ(xᵢ − x̄)² / (n − 1)`.

**notes**: Returns null for groups with fewer than 2 non-null values. Requires Spark ≥ 2.0.
