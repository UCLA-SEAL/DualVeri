# P48 — InnerJoinRowsMatchedPairProduct

**statement**: For any upstream Spark workload on arbitrary data, computing an inner join of two pipelines yields an output where every output row is formed by concatenating a matching left row and a matching right row — the output multiplicity for any (left_row, right_row) pair equals the product of their individual multiplicities in the respective inputs.

**notes**: Binary operator. Requires Spark ≥ 2.0.
