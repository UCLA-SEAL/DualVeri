# P98 — SizeFlattenPairTransformVsDoubleFlatten

**statement**: In any Spark workload on arbitrary data, replacing `size(flatten(transform(arr, x -> array(x, x))))` with `size(flatten(array(arr, arr)))` yields identical results, because both create two copies of the input elements — one element-wise via transform and one by duplicating the whole array before flattening.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
