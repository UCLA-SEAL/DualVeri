import LeanDBProof.Domain.String
import LeanDBProof.Domain.Nat
import LeanDBProof.Domain.Date

/-! # Framework domain extensions

Project-side extensions to Lean stdlib that the UDF catalog
relies on.

* `LeanDBProof.Domain.String` — hand-rolled Lean implementations
  of operations Python's stdlib has but Lean's does not
  (`String.toHexUpper`, `base64EncodeBytes`). Empirically verified
  byte-exact equal to Python's `s.encode('utf-8').hex().upper()`
  and `base64.b64encode(bytes).decode('ascii')` respectively.

* `LeanDBProof.Domain.Nat` — `Nat.popCount`, the population count
  Spark `F.bit_count` needs (no core / Mathlib equivalent). Verified
  equal to Python `int.bit_count()`.

* `LeanDBProof.Domain.Date` — Spark date builtins over
  `Std.Time.PlainDate` (proleptic Gregorian, matching Spark 3.0+):
  accessors, arithmetic, `last_day` / `monthname` / `next_day` /
  `trunc` / `date_format`. Verified against Spark example outputs.
-/
