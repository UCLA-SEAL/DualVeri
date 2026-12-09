# P66 — UnpersistRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.unpersist()` to the pipeline yields an output bag identical to the input bag — unpersisting only removes cached storage state and does not alter any row.

**notes**: Requires Spark ≥ 2.0.
