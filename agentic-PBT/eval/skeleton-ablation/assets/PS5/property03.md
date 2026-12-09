# P03 — DistinctOutputSubset

**statement**: For any upstream Spark workload on arbitrary data, appending `.distinct()` to the pipeline yields an output bag whose elements are a subset of the input bag's distinct values — distinct can only remove duplicate occurrences and never introduces a row that was not present in the input.

**notes**: Requires Spark ≥ 2.0.
