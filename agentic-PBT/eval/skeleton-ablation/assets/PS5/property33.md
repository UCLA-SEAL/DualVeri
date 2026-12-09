# P33 — ObserveRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.observe(name, *exprs)` to the pipeline yields an output bag identical to the input bag — `observe` attaches side-channel metric collection to the query and passes every row through unchanged.

**notes**: Requires Spark ≥ 3.3.
