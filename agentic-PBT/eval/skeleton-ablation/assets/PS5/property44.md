# P44 — GlobalAggCountMatchesInputMultiplicity

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.count('*'))` (no grouping) to the pipeline yields a single output row whose count value equals the total number of rows in the input bag.

**notes**: Requires Spark ≥ 2.0.
