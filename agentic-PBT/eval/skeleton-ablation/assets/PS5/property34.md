# P34 — IntersectAllRowsBagIntersection

**statement**: For any upstream Spark workload on arbitrary data, computing `.intersectAll(right)` of two pipelines yields an output bag whose row multiplicities are exactly `min(left_count(row), right_count(row))` for every distinct row — a precise multiset intersection.

**notes**: Binary operator; implements INTERSECT ALL. Requires Spark ≥ 2.4.
