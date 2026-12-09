# P41 — PivotCountMatchesInputMultiplicity

**statement**: For any upstream Spark workload on arbitrary data, appending a `.groupBy(key).pivot(col).count()` to the pipeline yields output rows where each pivot cell value equals the number of input rows with the corresponding (key, pivot_value) combination.

**notes**: Requires Spark ≥ 2.0.
