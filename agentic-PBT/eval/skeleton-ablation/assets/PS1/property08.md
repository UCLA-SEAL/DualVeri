# P08 — SizeZipWithSelf

**statement**: In any Spark workload on arbitrary data, replacing `size(zip_with(arr, arr, (x, y) -> ...))` with `size(arr)` yields identical results, because zip_with over an array and itself emits exactly one element per original position.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
