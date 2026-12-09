# P66 — IntAnyEven3NullAwareExists

**statement**: In any Spark workload on arbitrary data, replacing a Python UDF that implements null-aware existential quantification for even numbers over three columns, with the built-in `F.exists(F.array(col_a, col_b, col_c), lambda x: F.pmod(x, 2) == 0)` yields identical per-row results, because Spark's higher-order `exists` on an array of nullable integers and a Python three-valued existential predicate agree, including null-short-circuit behavior.

**notes**: Output follows three-valued logic: True if any even element exists, null if none found but null elements present, False if no even elements and no nulls. Output is boolean.
