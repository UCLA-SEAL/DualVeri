# P75 — FullOuterJoinRowsMatchedOrNullExtended

**statement**: For any upstream Spark workload on arbitrary data, computing a full outer join of two pipelines yields an output where every row from both left and right inputs appears at least once — matched pairs are combined with product multiplicity, and unmatched rows on either side appear with null-extended columns on the missing side.

**notes**: Binary operator. Requires Spark ≥ 2.0.
