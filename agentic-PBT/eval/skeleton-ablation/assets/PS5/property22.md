# P22 — UnionRowsBagUnion

**statement**: For any upstream Spark workload on arbitrary data, computing `.union(right)` of two pipelines yields an output bag whose row multiplicities are exactly the sum of multiplicities from the left and right input bags — `union` is UNION ALL and preserves every row from both sides.

**notes**: Binary operator. Requires Spark ≥ 2.0.
