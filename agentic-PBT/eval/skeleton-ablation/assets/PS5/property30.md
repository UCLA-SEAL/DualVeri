# P30 — ExceptAllRowsBagDifference

**statement**: For any upstream Spark workload on arbitrary data, computing `.exceptAll(right)` of two pipelines yields an output bag whose row multiplicities are exactly `max(left_count(row) − right_count(row), 0)` for every distinct row — a precise multiset difference.

**notes**: Binary operator. Requires Spark ≥ 2.4.
