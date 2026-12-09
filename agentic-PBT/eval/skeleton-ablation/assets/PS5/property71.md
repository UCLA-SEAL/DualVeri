# P71 — LeftOuterJoinRowsMatchedOrNullExtended

**statement**: For any upstream Spark workload on arbitrary data, computing a left outer join of two pipelines yields an output where every left row appears at least once — matched left rows are combined with their matching right rows (product of multiplicities), and unmatched left rows appear once with null-extended right columns.

**notes**: Binary operator. Requires Spark ≥ 2.0.
