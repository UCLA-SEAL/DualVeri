# P62 — IntModularYmdMakeDate

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x, y, z: datetime.date(2000 + (x % 50), 1 + (y % 12), 1 + (z % 28))` with the built-in `F.make_date(2000 + F.pmod(col_a, 50), 1 + F.pmod(col_b, 12), 1 + F.pmod(col_c, 28))` yields identical per-row results, because Spark SQL date construction from modularly-normalized components and Python `datetime.date` construction agree, including negative-integer modulo edge cases.

**notes**: Both sides return null when any input is null. Output is date value; exact match expected.
