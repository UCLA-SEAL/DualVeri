# P100 — ArrayPositionZeroSortedVsNegativeCount

**statement**: In any Spark workload on arbitrary data, replacing `array_position(array_sort(arr), 0)` with `if(coalesce(array_contains(arr, 0), false), size(filter(arr, x -> x is not null and x < 0)) + 1, 0)` yields identical results, because in a sorted integer array the first zero appears exactly after all negative elements if zero exists, otherwise position is 0.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
