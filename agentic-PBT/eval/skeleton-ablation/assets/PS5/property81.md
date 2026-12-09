# P81 — RightOuterJoinRowsMatchedOrNullExtended

**statement**: For any upstream Spark workload on arbitrary data, computing a right outer join of two pipelines yields an output where every right row appears at least once — matched right rows are combined with their matching left rows (product of multiplicities), and unmatched right rows appear once with null-extended left columns.

**notes**: Binary operator. Requires Spark ≥ 2.0.
