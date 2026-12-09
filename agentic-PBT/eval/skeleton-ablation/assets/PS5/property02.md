# P02 — OrderByRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.orderBy(...)` to the pipeline yields an output bag identical to the input bag — every row is preserved with the same multiplicity, only the physical ordering changes.

**notes**: Requires Spark ≥ 2.0.
