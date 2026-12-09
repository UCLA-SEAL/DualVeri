# P24 — StringLikeAnyCharGapAtoB

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: any((x[i] == 'a' and x[i+2] == 'b') for i in range(len(x) - 2))` with the built-in `F.like(col, '%a_b%')` yields identical per-row results, because SQL LIKE wildcard matching with a one-character gap is equivalent to an explicit Python sliding-window scan, including short-string and embedded-match edge cases.

**notes**: Both sides return null when any input is null. Output is boolean.
