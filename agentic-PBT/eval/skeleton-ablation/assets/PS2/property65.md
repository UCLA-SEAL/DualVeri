# P65 — DateMonthNameEnglishByMonthTable

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: ('Jan','Feb','Mar','Apr','May','Jun','Jul','Aug','Sep','Oct','Nov','Dec')[x.month - 1]` with the built-in `F.monthname(col)` yields identical per-row results, because Spark's month-name calendar builtin and an explicit Python month abbreviation table agree on fixed English three-letter names.

**notes**: Both sides return null when any input is null. Output is string; exact match expected.
