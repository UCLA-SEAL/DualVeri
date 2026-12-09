# P43 — PersistRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.persist(storageLevel)` to the pipeline yields an output bag identical to the input bag — persist changes only materialization strategy and does not alter any row.

**notes**: Requires Spark ≥ 2.0.
