# P51 — StringCollapseAsciiSpaceRunsByRegexpReplace

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF that collapses consecutive ASCII spaces using an explicit predecessor-scan, with the built-in `F.regexp_replace(col, ' +', ' ')` yields identical per-row results, because Spark's regex run-replacement semantics and an explicit Python predecessor-scan agree, including leading/trailing runs and non-ASCII whitespace.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
