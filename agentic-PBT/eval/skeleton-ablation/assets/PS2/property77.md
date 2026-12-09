# P77 — StringSanitizedAsciiInitCap

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: ''.join(ch if (ch == ' ' or ch.isalpha()) else ' ' for ch in x).title()` with the built-in `F.initcap(F.regexp_replace(col, '[^A-Za-z ]', ' '))` yields identical per-row results, because Spark's `initcap` word-case builtin and an explicit Python state-machine over a sanitised ASCII domain agree, including delimiter preservation, empty strings, and null propagation.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
