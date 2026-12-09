/-! # Nat extras — bit operations Lean stdlib lacks

Hand-rolled Lean implementation of the one `Nat` bit operation the
UDF catalog uses that core / Mathlib / Batteries ship no equivalent
for:

* `Nat.popCount` ≡ Python `int.bit_count()` — Spark `F.bit_count`
  over non-negative integers. Counts the set bits in the base-2
  representation. Verified equal to Python on `0` (→0), `1` (→1),
  `5`=0b101 (→2), `13`=0b1101 (→3), `255` (→8), `1024`=2^10 (→1).
  Implemented via core base-2 digit rendering (`Nat.toDigits 2`),
  counting the `'1'` digits.
-/

/-- Population count: the number of set bits in the binary
    representation of `n`. Matches Python `int.bit_count()` and Spark
    `F.bit_count` on non-negative integers. -/
def Nat.popCount (n : Nat) : Nat :=
  ((Nat.toDigits 2 n).filter (· = '1')).length
