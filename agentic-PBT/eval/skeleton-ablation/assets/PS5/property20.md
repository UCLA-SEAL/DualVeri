# P20 — HintRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.hint(strategy)` to the pipeline yields an output bag identical to the input bag — optimizer hints are planner directives that do not alter row values or multiplicities.

**notes**: Requires Spark ≥ 2.2.
