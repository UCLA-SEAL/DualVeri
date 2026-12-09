# P21 — SizeFlattenSingletonRepeatTransform

**statement**: In any Spark workload on arbitrary data, replacing `size(flatten(transform(arr, x -> array_repeat(x, 1))))` with `size(arr)` yields identical results, because wrapping each element in a length-1 repeat and flattening reconstructs the original array.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
