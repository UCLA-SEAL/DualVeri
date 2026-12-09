# P59 — IntThousandsGroupedFormatNumber

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: format(x, ',d')` with the built-in `F.format_number(col, 0)` yields identical per-row results, because Spark's `format_number` grouping with zero fractional digits and Python's comma-grouped integer formatting agree, including sign placement and thousands-boundary cases.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
