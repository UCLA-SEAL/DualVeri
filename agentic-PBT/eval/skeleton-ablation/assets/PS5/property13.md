# P13 — DropNaOutputSubset

**statement**: For any upstream Spark workload on arbitrary data, appending `.dropna()` to the pipeline yields an output bag that is a submultiset of the input bag — only rows that exceed the configured null threshold are discarded; surviving rows are unchanged.

**notes**: Requires Spark ≥ 2.0.
