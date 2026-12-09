# P09 — StringLevenshteinEditDistance

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF that implements Levenshtein edit distance via a dynamic-programming algorithm, with the built-in `F.levenshtein(col_a, col_b)` yields identical per-row results, because Spark's native edit-distance primitive and an explicit Python dynamic-programming algorithm agree, including non-obvious string boundary cases.

**notes**: Both sides return null when any input is null. Output is exact integer.
