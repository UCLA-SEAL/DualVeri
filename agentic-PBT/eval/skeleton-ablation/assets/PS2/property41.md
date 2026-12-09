# P41 — BoolImplicationCaseWhen

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y: None if x is None else (y if x else True)` with the built-in `F.when(col_a.isNull(), F.lit(None)).when(col_a, col_b).otherwise(F.lit(True))` yields identical per-row results, because the explicit null branch makes the CASE expression null-preserving on the antecedent, matching the UDF's `None if x is None` guard.

**notes**: Both sides return null exactly when `col_a` is null; output is boolean.
