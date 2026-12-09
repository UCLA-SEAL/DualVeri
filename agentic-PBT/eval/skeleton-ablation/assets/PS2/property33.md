# P33 — StringFiniteMapLookupByElementAt

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: {'ant': 1, 'bee': 2, 'cat': 3, 'dog': 4}.get(x)` with the built-in `F.element_at(F.create_map(lit('ant'), lit(1), lit('bee'), lit(2), lit('cat'), lit(3), lit('dog'), lit(4)), col)` yields identical per-row results, because Spark SQL map lookup and Python dictionary `.get()` agree, including the absent-key/null-result behavior.

**notes**: Both sides return null when any input is null. Output is exact integer.
