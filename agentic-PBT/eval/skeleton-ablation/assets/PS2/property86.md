# P86 — StringSecondPipeFieldBySplitPart

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: x.split('|')[1] if '|' in x else ''` with the built-in `F.split_part(col, '|', 2)` yields identical per-row results, because Spark SQL `split_part` one-based delimiter-field extraction and Python literal string splitting agree, including empty-field and missing-delimiter edge cases.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
