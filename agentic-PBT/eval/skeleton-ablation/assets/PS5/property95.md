# P95 — WindowDenseRankAddsRankRows

**statement**: For any upstream Spark workload on arbitrary data, appending a `F.dense_rank().over(window)` expression to the pipeline yields an output bag identical to the input bag — each input row is annotated with a 1-based dense rank (no gaps for ties) within its partition according to the window ordering.

**notes**: Requires Spark ≥ 2.0.
