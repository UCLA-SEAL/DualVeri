# P02 — CountNonNullFilterVsAggregate

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(arr, x -> x is not null))` with `aggregate(arr, 0, (acc, x) -> acc + (if x is null then 0 else 1))` yields identical results, because both count exactly the non-null elements of the array.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
