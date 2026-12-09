# P94 — WindowRowNumberAddsSequentialRows

**statement**: For any upstream Spark workload on arbitrary data, appending a `F.row_number().over(window)` expression to the pipeline yields an output bag identical to the input bag — each input row is preserved and annotated with a sequential 1-based integer within its partition according to the window ordering.

**notes**: Requires Spark ≥ 2.0.
