# P91 — StringUnicodeNormalizeNfc

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: unicodedata.normalize('NFC', x)` with the built-in `F.normalize(col, 'NFC')` yields identical per-row results, because Spark/JVM Unicode NFC normalization and Python's Unicode database normalization should agree on canonical composition.


**notes**: Both sides return null when any input is null. Output is string; exact match expected.
