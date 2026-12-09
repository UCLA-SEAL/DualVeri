# P67 — ExistsNullVsArrayPositionIsNullTransform

**statement**: In any Spark workload on arbitrary data, replacing `exists(arr, x -> x is null)` with `array_position(transform(arr, x -> x is null), true) > 0` yields identical results, because the isNull transform marks null positions as true, and array_position > 0 detects any such position.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
