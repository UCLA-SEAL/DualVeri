# P35 — LeftSemiJoinRowsMatchedLeftSubset

**statement**: For any upstream Spark workload on arbitrary data, computing a left semi join of two pipelines yields an output bag that is a submultiset of the left input bag — only left rows with at least one matching key in the right input are retained, each with its original multiplicity.

**notes**: Binary operator. Requires Spark ≥ 2.0.
