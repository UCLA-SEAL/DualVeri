# P28 — IntersectRowsDistinctIntersection

**statement**: For any upstream Spark workload on arbitrary data, computing `.intersect(right)` of two pipelines yields an output bag containing exactly the distinct rows that appear in both left and right inputs — duplicates within either input are collapsed.

**notes**: Binary operator; implements INTERSECT DISTINCT. Requires Spark ≥ 2.0.
