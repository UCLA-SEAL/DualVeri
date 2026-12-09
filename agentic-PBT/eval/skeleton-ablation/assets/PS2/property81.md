# P81 — DoubleFiniteIntegralByRint

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF (`lambda x: None if x is None else (False if (x != x or x == float('inf') or x == float('-inf')) else x == int(x))`) with `F.when(col.isNull(), F.lit(None)).when(F.isnan(col) | (col == F.lit(float('inf'))) | (col == F.lit(float('-inf'))), F.lit(False)).otherwise(F.rint(col) == col)` yields identical per-row results, because both expressions return null for null input, false for NaN and ±infinity, and agree on whether the value equals its nearest integer for all other finite doubles.

**notes**: The original property card used bare `F.rint(col) == col` on the PySpark side, which returns true (not false) for ±infinity (since rint(inf) = inf and inf == inf = true under Spark SQL). The proof-origin adds explicit when(isnan|inf|-inf, false) handling on the PySpark side to match the UDF's behaviour. Output is boolean; both sides return null when input is null.
