# P12 — LimitOutputSubset

**statement**: For any upstream Spark workload on arbitrary data, appending `.limit(n)` to the pipeline yields an output bag that is a submultiset of the input bag — every returned row came from the input, and no new rows are created.

**notes**: Requires Spark ≥ 2.0.
