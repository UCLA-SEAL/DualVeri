# P45 — IntMedian3ByArraySortComparisonNetwork

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF that computes the median-of-three via an explicit comparison network, with the built-in `F.array_sort(F.array(col_a, col_b, col_c))[1]` yields identical per-row results, because Spark's `array_sort` plus array indexing computes the same median-of-three value as a Python comparison network, including duplicates and explicit null propagation.

**notes**: Both sides return null when any input is null. Output is exact integer.
