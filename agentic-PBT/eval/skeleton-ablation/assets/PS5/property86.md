# P86 — TransformIdentityRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending an identity `.transform(fn)` call to the pipeline yields an output bag identical to the input bag — an identity transform returns the same logical DataFrame and must preserve every row.

**notes**: Requires Spark ≥ 3.0.
