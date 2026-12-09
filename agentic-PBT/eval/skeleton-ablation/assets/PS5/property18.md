# P18 — CacheRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.cache()` to the pipeline yields an output bag identical to the input bag — caching only marks the DataFrame for in-memory storage and does not alter any row.

**notes**: Requires Spark ≥ 2.0.
