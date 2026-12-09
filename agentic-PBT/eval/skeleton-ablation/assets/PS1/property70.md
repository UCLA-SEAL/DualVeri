# P70 — CountMirrorEqualZipWithReverseSwap

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(zip_with(arr, reverse(arr), (x, y) -> x <=> y), z -> z))` with `size(filter(zip_with(reverse(arr), arr, (x, y) -> x <=> y), z -> z))` yields identical results, because null-safe equality is symmetric and swapping operands does not change the count of matching mirror pairs.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
