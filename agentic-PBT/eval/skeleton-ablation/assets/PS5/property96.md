# P96 — WindowRankAddsGappedRankRows

**statement**: For any upstream Spark workload on arbitrary data, appending a `F.rank().over(window)` expression to the pipeline yields an output bag identical to the input bag — each input row is annotated with a 1-based gapped rank within its partition, where tied rows share the same rank and the next distinct rank skips accordingly.

**notes**: Requires Spark ≥ 2.0.
