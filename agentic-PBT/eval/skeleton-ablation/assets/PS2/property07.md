# P07 — StringAsciiDigitsOnlyRegexFullMatch

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: all('0' <= c <= '9' for c in x)` with the built-in `F.rlike(col, '\\A[0-9]*\\z')` yields identical per-row results, because a Spark Java-regex full-string ASCII digit recognizer and a Python per-character range predicate are equivalent, including empty strings and anchoring behavior.

**notes**: Both sides return null when any input is null. Output is boolean.
