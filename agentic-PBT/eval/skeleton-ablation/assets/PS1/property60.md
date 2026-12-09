# P60 — ArrayMinMaxEqualVsDistinctNonNullAtMostOne

**statement**: In any Spark workload on arbitrary data, replacing `coalesce(array_min(coalesce(arr, array())) = array_max(coalesce(arr, array())), true)` with `size(array_distinct(filter(coalesce(arr, array()), x -> x is not null))) <= 1` yields identical results, because a null-normalised array has equal min and max (or is empty, in which case the coalesce to true fires) exactly when it contains at most one distinct non-null value.

**notes**: The original property card used `coalesce(array_min(arr), 0) = coalesce(array_max(arr), 0)`, which disagrees with the RHS when arr contains NaN (NaN ≠ NaN under SQL equality). The proof-origin normalises arr to an empty array before computing min/max, then wraps the min=max equality in `coalesce(..., true)` so that an empty array (min=max=null) correctly yields true on both sides. Requires Spark ≥ 3.1.
