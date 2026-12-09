# P85 — MapInPandasIdentityRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending an identity `.mapInPandas(fn, schema)` transformation to the pipeline yields an output bag identical to the input bag — the identity function passes every row through the vectorized Python boundary unchanged.

**notes**: Requires Spark ≥ 3.0.
