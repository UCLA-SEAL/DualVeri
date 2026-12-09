# P15 — StringFindInSetCommaIndex

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y: 0 if ',' in x else (y.split(',').index(x) + 1 if x in y.split(',') else 0)` with the built-in `F.find_in_set(col_a, col_b)` yields identical per-row results, because Spark's SQL comma-set parser and 1-based/zero-sentinel indexing matches an explicit Python split/index implementation, including commas inside the searched string.

**notes**: Both sides return null when any input is null. Output is exact integer.
