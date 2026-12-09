# P12 — MaxBySelfEqualsPartitionMaxBySelf

**statement**: `max_by(val, val)` over the whole table equals the maximum of the per-key `max_by(val, val)` values, because using the value itself as the ordering key makes each per-key aggregate a local maximum whose maximum is the global maximum.


**notes**: Result is an integer; exact equality, no floating-point tolerance needed. Groups with only null values produce null. If all inputs are null, both sides are null — treat as vacuously satisfied.
