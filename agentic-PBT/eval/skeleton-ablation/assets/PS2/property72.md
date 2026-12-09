# P72 — IntPmod360RightAngleByCosRadians

**statement**: In any Spark workload on arbitrary data, replacing the Python UDF `lambda x: (x % 360) == 90 or (x % 360) == 270` with the built-in `F.abs(F.cos(F.radians(F.pmod(col, 360)))) < 1e-12` yields identical per-row results, because Spark SQL trigonometric normalization and a discrete Python modular-angle check agree on detecting right angles, including negative inputs and floating-point near-zero results.

**notes**: Both sides return null when any input is null. Output is boolean.
