# P97 — DoubleLog1pDomainNaNBoundary

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: (x != x) or (x < -1.0)` with the built-in `F.isnan(F.log1p(col))` yields identical per-row results, because Spark `log1p` should produce NaN exactly when the input is already NaN or below -1.0, which a Python explicit domain predicate tests directly.


**notes**: Both sides return null when any input is null. Output is boolean.
