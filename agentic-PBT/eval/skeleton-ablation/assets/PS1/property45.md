# P45 — ArrayPositionAfterRemoveZeroIsZero

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(array_position(array_remove(arr, 0), 0), 0)` with `0` yields identical results, because removing all zeros guarantees that searching for zero afterwards always returns position 0.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
