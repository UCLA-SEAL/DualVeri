# P63 — GlobalAggVarianceMatchesInputSampleVariance

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.variance(col))` to the pipeline yields a single output row whose variance value equals the sample variance of all non-null values of `col`, computed as `Σ(xᵢ − x̄)² / (n − 1)`.

**notes**: Returns null for n < 2 or all-null column. Requires Spark ≥ 2.0.
