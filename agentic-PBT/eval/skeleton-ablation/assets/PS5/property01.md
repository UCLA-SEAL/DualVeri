# P01 — FilterOutputSubset

**statement**: For any upstream Spark workload on arbitrary data, appending a deterministic `.filter(predicate)` to the pipeline yields an output bag that is a submultiset of the input bag — every output row existed in the input with the same multiplicity, and no row is added or modified.

**notes**: Requires Spark ≥ 2.0.
