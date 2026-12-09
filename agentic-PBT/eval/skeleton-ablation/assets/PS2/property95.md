# P95 — StringJsonTopLevelTargetNonNullByGetJsonObject

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF that parses JSON and checks whether the top-level 'target' key is present and non-null, with the built-in `F.get_json_object(col, '$.target').isNotNull()` yields identical per-row results, because Spark JSONPath extraction and Python JSON parsing agree, including invalid JSON, missing keys, JSON null values, and non-null falsy values.

**notes**: Both sides return null when any input is null. Output is boolean.
