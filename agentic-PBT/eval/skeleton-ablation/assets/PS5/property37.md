# P37 — SubtractRowsDistinctDifference

**statement**: For any upstream Spark workload on arbitrary data, computing `.subtract(right)` of two pipelines yields an output bag containing exactly the distinct rows of the left input that do not appear in the right input — implements EXCEPT DISTINCT semantics.

**notes**: Binary operator. Requires Spark ≥ 2.0.
