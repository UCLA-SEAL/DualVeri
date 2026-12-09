# P75 — StringLiteralAbaRegexpCount

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.count('aba')` with the built-in `F.regexp_count(col, 'aba')` yields identical per-row results, because Spark's Java-regex occurrence counter and Python's non-overlapping literal substring `count` agree on the literal pattern 'aba', including overlap-shaped inputs.

**notes**: Both sides return null when any input is null. Output is exact integer.
