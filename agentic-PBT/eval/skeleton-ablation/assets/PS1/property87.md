# P87 — ArrayPositionZeroVsPredicateTransformPosition

**statement**: In any Spark workload on arbitrary data, replacing `array_position(arr, 0)` with `array_position(transform(arr, x -> x = 0), true)` yields identical results, because the boolean predicate transform marks exactly the same positions that array_position finds when searching for zero.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
