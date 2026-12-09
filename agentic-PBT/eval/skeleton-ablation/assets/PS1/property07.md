# P07 — ArrayContainsZeroVsArrayPosition

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(array_contains(arr, 0), false)` with `coalesce(array_position(arr, 0) > 0, false)` yields identical results, because array_contains(arr, 0) is true exactly when array_position returns a positive 1-based index, with coalesce normalising the null case on both sides.

**notes**: Both expressions are coalesced to `false` when `arr` is NULL. Requires Spark ≥ 3.1.
