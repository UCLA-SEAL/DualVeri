# P80 — SizeZipWithEmptyRightVsSize

**statement**: In any Spark workload on arbitrary data, replacing `size(zip_with(arr, cast(array() as array<int>), (x, _) -> x))` with `size(arr)` yields identical results, because zipping with an empty array and returning the left element reconstructs an array of the original length.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
