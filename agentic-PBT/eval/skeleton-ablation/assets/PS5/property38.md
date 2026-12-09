# P38 — OffsetOutputSubset

**statement**: For any upstream Spark workload on arbitrary data, appending `.offset(k)` to the pipeline yields an output bag that is a submultiset of the input bag — only rows after the first `k` are retained, and no new rows are introduced.

**notes**: Requires Spark ≥ 3.4.
