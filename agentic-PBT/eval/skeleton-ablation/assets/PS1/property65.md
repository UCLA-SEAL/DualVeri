# P65 — CountPositiveFilterVsIndicatorTransformFilter

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(arr, x -> x is not null and x > 0))` with `size(filter(transform(arr, x -> if(x is not null and x > 0, 1, 0)), x -> x = 1))` yields identical results, because the indicator transform marks exactly the same positions as the direct filter.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
