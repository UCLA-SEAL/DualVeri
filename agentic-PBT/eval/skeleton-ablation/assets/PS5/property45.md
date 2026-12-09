# P45 — UnionByNameRowsNameAlignedBagUnion

**statement**: For any upstream Spark workload on arbitrary data, computing `.unionByName(right)` of two pipelines yields an output bag whose row multiplicities equal the sum of multiplicities from both inputs after aligning columns by name — every row from both sides is preserved.

**notes**: Binary operator; column alignment is by name, not position. Requires Spark ≥ 2.3.
