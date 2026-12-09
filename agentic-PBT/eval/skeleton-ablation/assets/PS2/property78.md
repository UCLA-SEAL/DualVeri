# P78 — StringFirstAsciiDigitRunByRegexpExtract

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF that scans for the first run of ASCII digit characters, with the built-in `F.regexp_extract(col, '[0-9]+', 0)` yields identical per-row results, because Spark Java-regex substring extraction and a Python manual scanner agree, including Spark's empty-string no-match convention and ASCII-only digit semantics.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
