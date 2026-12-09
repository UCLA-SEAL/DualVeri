# P62 — GroupByStddevMatchesInputSampleStddev

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).agg(F.stddev(col))` to the pipeline yields one output row per distinct key value, where the stddev field equals the sample standard deviation of the non-null values of `col` for rows sharing that key, computed as `sqrt(Σ(xᵢ − x̄)² / (n − 1))`.

**notes**: Returns null for groups with fewer than 2 non-null values. Requires Spark ≥ 2.0.
