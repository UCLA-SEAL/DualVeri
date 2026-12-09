# P35 — DateMonthStartMonthsBetween

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y: float((y.year - x.year) * 12 + (y.month - x.month))` with the built-in `F.months_between(F.make_date(year(col_b), month(col_b), 1), F.make_date(year(col_a), month(col_a), 1), False)` yields identical per-row results, because Spark's calendar-aware `months_between` on canonical month starts and a Python linear month-index formula agree, avoiding day-count ambiguity.

**notes**: Both sides return null when any input is null. Output is floating-point; a small tolerance ε may be needed for boundary cases.
