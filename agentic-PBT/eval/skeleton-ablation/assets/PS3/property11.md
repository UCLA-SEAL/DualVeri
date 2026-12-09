# P11 — MinBySelfEqualsPartitionMinBySelf

**statement**: `min_by(val, val)` over the whole table equals `array_min` of the per-key `min_by(val, val)` values, because using the same integer column as both value and ordering makes `min_by` behave as a decomposable minimum.


**notes**: Result is an integer; exact equality, no floating-point tolerance needed. Null values: `min_by` with a null ordering key contributes no smaller non-null value; groups with only null values produce null. If all inputs are null, both sides are null — treat as vacuously satisfied.
