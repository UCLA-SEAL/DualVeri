# P02 — CountIfGeqPartitionMax

**statement**: `count_if(val)` over the whole table is ≥ the maximum per-key `count_if(val)`, because each key group is a subset of the rows counted globally.


**notes**: `count_if` counts only `TRUE`; `FALSE` and `NULL` are both ignored. Result is an exact integer; no floating-point tolerance needed. If the input is empty, the global result is 0 and the per-key side is undefined — treat as vacuously satisfied.
