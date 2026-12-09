# P49 — ExplodeOuterArrayRowsFlattenPreserveNullEmpty

**statement**: For any upstream Spark workload on arbitrary data, appending `explode_outer(array_col)` to the pipeline yields an output where each input row with a non-empty array of length `k` becomes `k` output rows, and each input row with a null or empty array becomes exactly one output row with the exploded column set to null.

**notes**: Requires Spark ≥ 2.3.
