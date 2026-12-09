# P90 — DoubleOutsideUnitIntervalByAcosNaN

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: (x != x) or x < -1.0 or x > 1.0` with the built-in `F.isnan(F.acos(col))` yields identical per-row results, because Spark `acos` produces NaN for inputs outside [-1, 1], which is equivalent to a Python explicit NaN/range predicate; null handling is explicit on both sides.

**notes**: Both sides return null when any input is null. Output is boolean.
