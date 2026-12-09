# P31 — StringReplaceOverlappingAAByB

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.replace('aa', 'b')` with the built-in `F.replace(col, 'aa', 'b')` yields identical per-row results, because SQL substring replacement and Python `str.replace` agree on non-overlapping left-to-right replacement for a fixed non-empty ASCII needle.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
