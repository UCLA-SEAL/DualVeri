# P55 — IntBoolStructJsonNullFields

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF that renders a two-field JSON object `{"i": x, "flag": y}` with explicit null tokens, with the built-in `F.to_json(F.struct(col_a.alias('i'), col_b.alias('flag')), {'ignoreNullFields': 'false'})` yields identical per-row results, because Spark's structured JSON encoder with explicit null-field retention and a Python JSON-token renderer agree on field order, JSON nulls, and lowercase boolean encoding.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
