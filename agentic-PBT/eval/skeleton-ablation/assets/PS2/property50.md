# P50 — StringLocateAAFromThirdPosition

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: 0 if x.find('aa', 2) < 0 else x.find('aa', 2) + 1` with the built-in `F.locate('aa', col, 3)` yields identical per-row results, because Spark's one-based locate-with-start-position semantics and Python's zero-based `find` API agree after converting between 1-based/0-based and missing-value conventions.

**notes**: Both sides return null when any input is null. Output is exact integer.
