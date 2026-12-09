# P89 — CountNegativeZipWithRepeatIdentity

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(zip_with(arr, array_repeat(0, size(arr)), (x, _) -> x), x -> x < 0))` with `size(filter(arr, x -> x < 0))` yields identical results, because zip_with with a dummy array and a lambda returning the left argument is an identity rewrite that does not alter element values.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
