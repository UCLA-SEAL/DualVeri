# P57 — RepartitionByRangeRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.repartitionByRange(k, col)` to the pipeline yields an output bag identical to the input bag — range partitioning redistributes rows across partitions by sort order without adding or removing any.

**notes**: Requires Spark ≥ 2.4.
