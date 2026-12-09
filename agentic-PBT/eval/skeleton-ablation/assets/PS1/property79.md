# P79 — ArrayPositionZeroFlattenSingletonTransform

**statement**: In any Spark workload on arbitrary data, replacing `array_position(flatten(transform(arr, x -> array(x))), 0)` with `array_position(arr, 0)` yields identical results, because flattening a transform that wraps each element in a singleton array reconstructs the original array exactly.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
