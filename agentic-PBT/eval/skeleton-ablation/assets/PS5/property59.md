# P59 — CheckpointRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.checkpoint()` to the pipeline yields an output bag identical to the input bag — durable checkpointing materializes the data for fault tolerance while preserving the complete row multiset.

**notes**: Requires Spark ≥ 2.1.
