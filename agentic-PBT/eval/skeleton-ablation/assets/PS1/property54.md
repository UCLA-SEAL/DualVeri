# P54 — SizeArraysZipSelf

**statement**: In any Spark workload on arbitrary data, replacing `size(arrays_zip(arr, arr))` with `size(arr)` yields identical results, because arrays_zip over an array with itself produces exactly one struct per original element.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
