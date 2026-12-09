# P43 — SizeVsAggregateCountAll

**statement**: In any Spark workload on arbitrary data, replacing `size(coalesce(arr, array()))` with `aggregate(coalesce(arr, array()), 0, (acc, x) -> acc + 1)` yields identical results, because both sides null-normalise the array before counting: a null array maps to 0 on both sides, and a non-null array is counted element-by-element on both sides.

**notes**: The original property card had `aggregate(arr, 0, ...)` on the RHS without the `coalesce` guard; the proof-origin (`class_code.py`) wraps both sides in `coalesce(arr, array())` so that a null array is treated as empty on both sides. Requires Spark ≥ 3.1.
