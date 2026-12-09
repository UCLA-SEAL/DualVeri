# P86 — SizeZipWithArrayRepeatSameLength

**statement**: In any Spark workload on arbitrary data, replacing `size(zip_with(arr, array_repeat(0, size(arr)), (x, _) -> x))` with `size(arr)` yields identical results, because zip_with length is preserved when both inputs have the same size.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
