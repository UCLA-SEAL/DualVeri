# P52 — SizeArrayRepeatNegativeFilterCount

**statement**: In any Spark workload on arbitrary data, replacing `size(array_repeat(0, size(filter(arr, x -> x is not null and x < 0))))` with `size(filter(arr, x -> x is not null and x < 0))` yields identical results, because array_repeat with count n produces an array of exactly n elements.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
