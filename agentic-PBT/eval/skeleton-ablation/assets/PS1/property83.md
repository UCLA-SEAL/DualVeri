# P83 — CountNullsViaNegativeComparisonTransformVsFilter

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(transform(arr, x -> x < 0), z -> z is null))` with `size(filter(arr, x -> x is null))` yields identical results, because comparing against zero preserves nullness exactly — a null element produces a null boolean.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
