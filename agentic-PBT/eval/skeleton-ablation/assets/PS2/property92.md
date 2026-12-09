# P92 — IntPmod256SingleByteByToBinaryHex

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF that constructs a single-byte binary value from an integer column via `x % 256`, with a Spark built-in hex-decode expression yields identical per-row results, because Spark hexadecimal text decoding to binary and Python single-byte construction after modulo normalization should produce the same binary output.

**notes**: Both sides return null when input is null. Output is binary; exact byte-level match expected.
