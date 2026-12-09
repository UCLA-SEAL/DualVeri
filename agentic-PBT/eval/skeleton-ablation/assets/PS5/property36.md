# P36 — LocalCheckpointRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.localCheckpoint()` to the pipeline yields an output bag identical to the input bag — local checkpointing materializes data for fault tolerance while preserving the complete row multiset.

**notes**: Requires Spark ≥ 2.1.
