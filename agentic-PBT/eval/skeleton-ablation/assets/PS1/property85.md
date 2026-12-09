# P85 — SizeNegativeFilterExceptOriginalIsZero

**statement**: In any Spark workload on arbitrary data, replacing `size(array_except(filter(arr, x -> x < 0), arr))` with `0` yields identical results, because the filtered negative subarray is always a subset of `arr`, so array_except removes all its elements.

**notes**: The filter predicate has no null guard (`x < 0`, not `x is not null and x < 0`); `x < 0` is NULL for any null element, which Spark's `filter` treats as excluded, same as a non-null false. Requires Spark ≥ 3.1.
