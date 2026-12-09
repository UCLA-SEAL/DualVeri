# P02 — StringTranslateAsciiVowelsDelete

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.translate({97: 52, 101: 51, 105: 49, 111: 48, 117: None, 121: None})` with the built-in `F.translate(col, 'aeiouy', '4310')` yields identical per-row results, because Spark SQL's character-position translate/delete behavior matches Python's ordinal `str.translate` table, including deletion of unmapped characters.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
