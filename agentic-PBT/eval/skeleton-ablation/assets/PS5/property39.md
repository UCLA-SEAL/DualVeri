# P39 — RollupCountMatchesGroupingSets

**statement**: For any upstream Spark workload on arbitrary data, appending a `.rollup(cols).count()` to the pipeline yields output rows whose count values match the per-group row multiplicities in the input bag for each rollup grouping set.

**notes**: Requires Spark ≥ 2.0.
