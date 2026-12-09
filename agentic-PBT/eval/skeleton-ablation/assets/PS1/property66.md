# P66 — CountSelfZipNullSafeEqualityVsSize

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(zip_with(arr, arr, (x, y) -> x <=> y), z -> z))` with `size(arr)` yields identical results, because null-safe self-equality is always true for every element, so filtering preserves all positions.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
