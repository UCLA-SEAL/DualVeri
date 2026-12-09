# P41 — SizeParityPartitionVsNonNullFilter

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(arr, x -> x is not null and x % 2 = 0)) + size(filter(arr, x -> x is not null and x % 2 != 0))` with `size(filter(arr, x -> x is not null))` yields identical results, because every non-null integer belongs to exactly one parity class.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
