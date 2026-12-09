# P08 — RepartitionRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.repartition(k)` to the pipeline yields an output bag identical to the input bag — physical redistribution across partitions does not add, remove, or modify any row.

**notes**: Requires Spark ≥ 2.0.
