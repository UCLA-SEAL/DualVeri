# P58 — IntAtLeastTwoNonNulls3

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y, z: ((x is not None) + (y is not None) + (z is not None)) >= 2` with the built-in `F.atleast_n_non_nulls(2, col_a, col_b, col_c)` yields identical per-row results, because Spark's null-counting predicate and Python None-counting logic should agree, exercising non-propagating null semantics.


**notes**: Both sides return null when any input is null. Output is boolean.
