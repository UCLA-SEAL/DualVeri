# P79 — SortRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.sort(...)` to the pipeline yields an output bag identical to the input bag — sorting only reorders rows and never adds, removes, or modifies any row.

**notes**: Requires Spark ≥ 2.0.
