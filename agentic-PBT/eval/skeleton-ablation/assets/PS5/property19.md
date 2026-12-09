# P19 — AliasRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.alias(name)` to the pipeline yields an output bag identical to the input bag — aliasing is a logical-name annotation that does not change row values or multiplicities.

**notes**: Requires Spark ≥ 2.0.
