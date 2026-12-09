# P16 — SizeArraysZipReverse

**statement**: In any Spark workload on arbitrary data, replacing `size(arrays_zip(arr, reverse(arr)))` with `size(arr)` yields identical results, because arrays_zip produces one struct per original element when both inputs have the same length.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
