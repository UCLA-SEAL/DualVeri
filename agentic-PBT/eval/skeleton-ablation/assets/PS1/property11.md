# P11 — SizeArrayRemoveZeroVsFilter

**statement**: In any Spark workload on arbitrary data, replacing `size(array_remove(arr, 0))` with `size(filter(arr, x -> x is null or x != 0))` yields identical results, because both count exactly the elements that are null or not equal to zero.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
