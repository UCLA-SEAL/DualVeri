# P40 — CubeCountMatchesGroupingSets

**statement**: For any upstream Spark workload on arbitrary data, appending a `.cube(cols).count()` to the pipeline yields output rows whose count values match the per-group row multiplicities in the input bag for each cube grouping set — including the grand total.

**notes**: Requires Spark ≥ 2.0.
