# P15 — SortWithinPartitionsRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.sortWithinPartitions(...)` to the pipeline yields an output bag identical to the input bag — intra-partition sorting only reorders rows within each partition and does not alter the row multiset.

**notes**: Requires Spark ≥ 2.0.
