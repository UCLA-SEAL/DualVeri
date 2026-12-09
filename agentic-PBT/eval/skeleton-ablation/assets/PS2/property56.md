# P56 — StringAsciiClassMaskByMask

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: ''.join('U' if 'A'<=c<='Z' else 'l' if 'a'<=c<='z' else 'd' if '0'<=c<='9' else 'o' for c in x)` with the built-in `F.mask(F.regexp_replace(col, '[^A-Za-z0-9]', '_'), 'U', 'l', 'd', 'o')` yields identical per-row results, because Spark's declarative masking builtin and an explicit Python ASCII character-class transducer agree, including punctuation, empty strings, and Unicode characters.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
