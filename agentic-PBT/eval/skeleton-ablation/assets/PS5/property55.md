# P55 — GlobalAggStddevMatchesInputSampleStddev

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.stddev(col))` to the pipeline yields a single output row whose stddev value equals the sample standard deviation of all non-null values of `col`, computed as `sqrt(Σ(xᵢ − x̄)² / (n − 1))`.

**notes**: Returns null for n < 2 or all-null column. Requires Spark ≥ 2.0.
