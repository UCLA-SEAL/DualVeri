# P100 — StringHexTryToBinaryValidity

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: (len(x) % 2 == 0) and all(ch in '0123456789abcdefABCDEF' for ch in x)` with the built-in `F.try_to_binary(col, 'hex').isNotNull()` yields identical per-row results, because Spark's malformed-input-to-null hexadecimal binary parser and a Python character-level validator should agree, including odd length, case-insensitivity, and Unicode-looking digits.


**notes**: Both sides return null when any input is null. Output is boolean.
