# P11 — DropDuplicatesOutputSubset

**statement**: For any upstream Spark workload on arbitrary data, appending `.dropDuplicates()` to the pipeline yields an output bag whose elements are a subset of the input bag's distinct values — `dropDuplicates` removes duplicate occurrences but never introduces a row that was absent from the input.

**notes**: Requires Spark ≥ 2.0.
