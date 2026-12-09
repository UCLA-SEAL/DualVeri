# P38 — ArrayPositionZeroDoubleReverse

**statement**: In any Spark workload on arbitrary data, replacing `array_position(reverse(reverse(arr)), 0)` with `array_position(arr, 0)` yields identical results, because double-reversing is the identity transformation and leaves element positions unchanged.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
