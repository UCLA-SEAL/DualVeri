# P06 — CoalesceRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.coalesce(k)` to the pipeline yields an output bag identical to the input bag — the full multiset of rows is preserved exactly; only physical partitioning changes.

**notes**: Requires Spark ≥ 2.0.
