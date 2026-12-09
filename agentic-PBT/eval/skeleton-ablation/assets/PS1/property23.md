# P23 — CountNullFilterVsSizeMinusNonNullFilter

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(arr, x -> x is null))` with `size(arr) - size(filter(arr, x -> x is not null))` yields identical results, because null and non-null elements partition the full array.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
