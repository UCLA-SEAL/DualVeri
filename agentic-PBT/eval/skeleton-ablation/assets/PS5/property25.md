# P25 — LeftAntiJoinRowsUnmatchedLeftSubset

**statement**: For any upstream Spark workload on arbitrary data, computing a left anti join of two pipelines yields an output bag that is a submultiset of the left input bag — only left rows whose join key has no match in the right input are retained, and no new rows are introduced.

**notes**: Binary operator. Requires Spark ≥ 2.0.
