# P81 — SizeZipWithNonNullFilterRightVsSize

**statement**: In any Spark workload on arbitrary data, replacing `size(zip_with(arr, filter(arr, x -> x is not null), (x, _) -> x))` with `size(arr)` yields identical results, because zip_with length equals the maximum input length, and the non-null filter is never longer than arr.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
