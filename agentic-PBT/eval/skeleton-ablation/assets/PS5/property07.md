# P07 — SelectRowsEqualInputProjection

**statement**: For any upstream Spark workload on arbitrary data, appending a column-selection `.select(cols)` (existing columns only) to the pipeline yields an output where each row is the corresponding input row projected to the selected columns, with multiplicity preserved exactly.

**notes**: Applies to selections of existing columns with no generator expressions. Requires Spark ≥ 2.0.
