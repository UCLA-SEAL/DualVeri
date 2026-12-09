# P48 — ModeBooleanDeterministicBoundedByPartitionModes

**statement**: `mode(DETERMINISTIC)(val)` over the whole table for boolean values lies between the minimum and maximum non-null per-key `mode(DETERMINISTIC)(val)` results, where `array_min` and `array_max` are taken over `array_compact` of per-key modes.

**notes**: Boolean values map to 0/1 for comparison; exact integer-style comparison, no floating-point tolerance needed. Spark deterministic mode with boolean values produces either `true` or `false`; the bounded property means the global mode is between the min and max of non-null per-key modes. Null per-key modes do not contribute to the bounds. If all per-key modes are null, both bounds are null — vacuously satisfied.
