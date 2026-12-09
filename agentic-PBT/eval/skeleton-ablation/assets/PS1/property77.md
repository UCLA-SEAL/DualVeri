# P77 — SizeArraysZipNonNullFilterVsSize

**statement**: In any Spark workload on arbitrary data, replacing `size(arrays_zip(arr, filter(arr, x -> x is not null)))` with `size(arr)` yields identical results, because arrays_zip length equals the maximum of both inputs, and the non-null filter is never longer than arr.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
