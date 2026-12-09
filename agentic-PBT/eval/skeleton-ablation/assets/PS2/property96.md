# P96 — StringAsciiOnlyByBitLengthCharLength

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: all(ord(ch) < 128 for ch in x)` with the built-in `F.bit_length(col) == (F.length(col) * 8)` yields identical per-row results, because Spark's string bit-length and character-length semantics and Python's code-point classification agree on detecting ASCII-only strings.

**notes**: Both sides return null when any input is null. Output is boolean.
