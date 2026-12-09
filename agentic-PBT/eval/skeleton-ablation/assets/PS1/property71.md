# P71 — SizeArrayUnionSingletonCommutative

**statement**: In any Spark workload on arbitrary data, replacing `size(array_union(array(0), arr))` with `size(array_union(arr, array(0)))` yields identical results, because union with a singleton has the same distinct-element count regardless of operand order.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
