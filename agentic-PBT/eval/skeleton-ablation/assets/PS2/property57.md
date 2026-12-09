# P57 — StringSoundexAsciiLetters

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `a Python UDF implementing Soundex encoding with class-collapsing and separator semantics` with the built-in `F.soundex(F.regexp_replace(col, '[^A-Za-z]', ''))` yields identical per-row results, because Spark's built-in phonetic Soundex encoder and an independently implemented Python algorithm should agree after ASCII-letter normalization.


**notes**: Both sides return null when any input is null. Output is string; exact match expected.
