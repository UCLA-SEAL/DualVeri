# P78 — CountSelfZipEqualityVsNonNullFilter

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(zip_with(arr, arr, (x, y) -> x = y), z -> z))` with `size(filter(arr, x -> x is not null))` yields identical results, because SQL equality makes each non-null element equal to itself while null elements evaluate to null and are excluded by the boolean filter.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
