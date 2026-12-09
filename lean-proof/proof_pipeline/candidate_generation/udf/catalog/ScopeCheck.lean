import LeanDBProof.Basic
open LeanDBProof

namespace UDFScopeCheck

-- carrier schemas
abbrev Sa_i : Schema := [⟨"a", Int⟩]
abbrev Sa_s : Schema := [⟨"a", String⟩]
abbrev Sab_i : Schema := [⟨"a", Int⟩, ⟨"b", Int⟩]
abbrev Sab_s : Schema := [⟨"a", String⟩, ⟨"b", String⟩]
abbrev Ssi : Schema := [⟨"a", String⟩, ⟨"b", Int⟩]

-- ===== batch 1: IN candidates that map directly to an Expr primitive =====

-- round_020 ascii(a)
noncomputable def r020 : Expr (Row Sa_s) Int :=
  Expr.compose (Expr.byName "a") Expr.ascii

-- round_030 octet_length(a)
noncomputable def r030 : Expr (Row Sa_s) Int :=
  Expr.compose (Expr.byName "a") Expr.octetLength

-- round_031 replace(a, "aa", "b")
noncomputable def r031 : Expr (Row Sa_s) String :=
  Expr.replace (Expr.byName "a") (Expr.lit "aa") (Expr.lit "b")

-- round_069 base64(encode(a, UTF-8))  =  cast String→ByteArray, then base64
noncomputable def r069 : Expr (Row Sa_s) String :=
  Expr.compose (Expr.byName "a")
    (Expr.compose (Expr.cast : Expr String ByteArray) Expr.base64)

-- round_016 overlay(a, "XY", 2, 3)
noncomputable def r016 : Expr (Row Sa_s) String :=
  Expr.overlay (Expr.byName "a") (Expr.lit "XY") (Expr.lit 2) (Expr.lit 3)

-- round_009 levenshtein(a, b)
noncomputable def r009 : Expr (Row Sab_s) Int :=
  Expr.levenshtein (Expr.byName "a") (Expr.byName "b")

-- round_019 greatest(a, b)
noncomputable def r019 : Expr (Row Sab_i) Int :=
  Expr.greatest (Expr.byName "a") (Expr.byName "b")

-- round_014 factorial(a)
noncomputable def r014 : Expr (Row Sa_i) Int :=
  Expr.compose (Expr.byName "a") Expr.factorial

-- round_036 (a & 31)
noncomputable def r036 : Expr (Row Sa_i) Int :=
  Expr.bitwiseAnd (Expr.byName "a") (Expr.lit 31)

-- round_083 bitwise_not(a)
noncomputable def r083 : Expr (Row Sa_i) Int :=
  Expr.compose (Expr.byName "a") Expr.bitwiseNot

-- round_067 nullif(a, b)  =  when (a == b) then null else a
noncomputable def r067 : Expr (Row Sab_i) Int :=
  Expr.when (Expr.eq (Expr.byName "a") (Expr.byName "b"))
    Expr.null (Expr.byName "a")

-- round_053 repeat(a, pmod(b, 6))
noncomputable def r053 : Expr (Row Ssi) String :=
  Expr.repeat (Expr.byName "a") (Expr.mod (Expr.byName "b") (Expr.lit 6))

-- ===== batch 2: split / concat / bool / nvl2 / array-scalar rewrites =====

abbrev S3i : Schema := [⟨"a", Int⟩, ⟨"b", Int⟩, ⟨"c", Int⟩]
abbrev S3s : Schema := [⟨"a", String⟩, ⟨"b", String⟩, ⟨"c", String⟩]
abbrev S2b : Schema := [⟨"a", Bool⟩, ⟨"b", Bool⟩]
abbrev Snvl2 : Schema := [⟨"x", Int⟩, ⟨"y", String⟩, ⟨"z", String⟩]

-- round_032 size(split(a, ';'))
noncomputable def r032 : Expr (Row Sa_s) Nat :=
  Expr.compose (Expr.split (Expr.byName "a") (Expr.lit ";")) Expr.size

-- round_086 split_part(a, '|', 2) = elementAt(split(a,'|'), 2)
noncomputable def r086 : Expr (Row Sa_s) (Option String) :=
  Expr.elementAt (Expr.split (Expr.byName "a") (Expr.lit "|")) (Expr.lit 2)

-- round_026 concat_ws('-', a, b, c)  (nested binary concatWs)
noncomputable def r026 : Expr (Row S3s) String :=
  Expr.concatWs "-" (Expr.byName "a")
    (Expr.concatWs "-" (Expr.byName "b") (Expr.byName "c"))

-- round_041 implication: when a then b else true  (Bool)
noncomputable def r041 : Expr (Row S2b) Bool :=
  Expr.when (Expr.byName "a") (Expr.byName "b") (Expr.lit true)

-- round_039 nvl2(x, y, z) = when (x is not null) y z
noncomputable def r039 : Expr (Row Snvl2) String :=
  Expr.when
    (Expr.compose (Expr.consRow "x" (Expr.byName "x") Expr.nilRow)
      (Expr.compose Expr.fst Expr.isNotNull))
    (Expr.byName "y") (Expr.byName "z")

-- round_061 array_min(array(a,b,c)) = least(a, least(b, c))  (strict core)
noncomputable def r061 : Expr (Row S3i) Int :=
  Expr.least (Expr.byName "a") (Expr.least (Expr.byName "b") (Expr.byName "c"))

-- round_076 array_contains(array(a,b,c), 0) = (a=0) ∨ (b=0) ∨ (c=0)
noncomputable def r076 : Expr (Row S3i) Bool :=
  Expr.or (Expr.eq (Expr.byName "a") (Expr.lit 0))
    (Expr.or (Expr.eq (Expr.byName "b") (Expr.lit 0))
      (Expr.eq (Expr.byName "c") (Expr.lit 0)))

-- round_052 size(filter(array(a,b,c), x>0)) = Σ (when x>0 then 1 else 0)
noncomputable def r052 : Expr (Row S3i) Int :=
  Expr.add
    (Expr.add
      (Expr.when (Expr.gt (Expr.byName "a") (Expr.lit 0)) (Expr.lit 1) (Expr.lit 0))
      (Expr.when (Expr.gt (Expr.byName "b") (Expr.lit 0)) (Expr.lit 1) (Expr.lit 0)))
    (Expr.when (Expr.gt (Expr.byName "c") (Expr.lit 0)) (Expr.lit 1) (Expr.lit 0))

-- round_006 hex(encode(a, UTF-8))  =  hex of the string's UTF-8 bytes
noncomputable def r006 : Expr (Row Sa_s) String :=
  Expr.compose (Expr.byName "a") Expr.hex

-- ===== batch 3: expanded model (date / array builder / new string fns) =====

open Std.Time (PlainDate)

abbrev Sdate : Schema := [⟨"a", PlainDate⟩]
abbrev Sdate2 : Schema := [⟨"a", PlainDate⟩, ⟨"b", PlainDate⟩]

-- date functions
noncomputable def d001 : Expr (Row Sdate) Int :=
  Expr.compose (Expr.byName "a") Expr.dayOfWeek
noncomputable def d003 : Expr (Row Sdate) PlainDate :=
  Expr.compose (Expr.byName "a") Expr.lastDay
noncomputable def d008 : Expr (Row Sdate) String :=
  Expr.compose (Expr.byName "a") (Expr.dateFormat "yyyy-MM-dd")
noncomputable def d010 : Expr (Row Sdate) PlainDate :=
  Expr.compose (Expr.byName "a") (Expr.nextDay "Mon")
noncomputable def d018 : Expr (Row Sdate2) Int :=
  Expr.dateDiff (Expr.byName "b") (Expr.byName "a")
noncomputable def d021 : Expr (Row Sdate) PlainDate :=
  Expr.compose (Expr.byName "a") (Expr.trunc "YEAR")
noncomputable def d060 : Expr (Row Sdate) PlainDate :=
  Expr.dateAdd (Expr.byName "a") (Expr.lit 17)
noncomputable def d062 : Expr (Row S3i) PlainDate :=
  Expr.makeDate (Expr.byName "a") (Expr.byName "b") (Expr.byName "c")
noncomputable def d094 : Expr (Row Sdate) PlainDate :=
  Expr.dateSub (Expr.byName "a") (Expr.compose (Expr.byName "a") Expr.weekDay)

-- array builder + functions
noncomputable def arr3i : Expr (Row S3i) (List (Option Int)) :=
  Expr.consArr (Expr.byName "a")
    (Expr.consArr (Expr.byName "b") (Expr.consArr (Expr.byName "c") Expr.nilArr))
-- round_037 size(array_distinct(array(a,b,c)))
noncomputable def a037 : Expr (Row S3i) Nat :=
  Expr.compose arr3i (Expr.compose Expr.arrayDistinct Expr.size)
-- round_063 array_compact(array(a,b,c))
noncomputable def a063 : Expr (Row S3i) (List Int) :=
  Expr.arrayCompact arr3i

-- new string functions
noncomputable def s002 : Expr (Row Sa_s) String :=
  Expr.translate (Expr.byName "a") (Expr.lit "aeiouy") (Expr.lit "4310")
noncomputable def s004 : Expr (Row Sa_i) Int :=
  Expr.compose (Expr.mod (Expr.byName "a") (Expr.lit 256)) Expr.bitCount
noncomputable def s005 : Expr (Row Sa_i) String :=
  Expr.compose (Expr.byName "a") Expr.bin
noncomputable def s015 : Expr (Row Sab_s) Int :=
  Expr.findInSet (Expr.byName "a") (Expr.byName "b")
noncomputable def s027 : Expr (Row Sa_s) String :=
  Expr.lpad (Expr.byName "a") (Expr.lit 7) (Expr.lit "0")
noncomputable def s040 : Expr (Row Sa_s) String :=
  Expr.compose (Expr.byName "a") Expr.urlEncode
noncomputable def s050 : Expr (Row Sa_s) Int :=
  Expr.locate (Expr.lit "aa") (Expr.byName "a") (Expr.lit 3)
noncomputable def s064 : Expr (Row Sa_s) String :=
  Expr.compose (Expr.byName "a") Expr.quote
noncomputable def s070 : Expr (Row Sa_i) String :=
  Expr.compose (Expr.add (Expr.mod (Expr.byName "a") (Expr.lit 95)) (Expr.lit 32))
    Expr.chr
noncomputable def s096 : Expr (Row Sa_s) Int :=
  Expr.compose (Expr.byName "a") Expr.length

-- ===== batch 4: array_join family, monthsBetween, like, type-feed checks =====

noncomputable def arr3s : Expr (Row S3s) (List (Option String)) :=
  Expr.consArr (Expr.byName "a")
    (Expr.consArr (Expr.byName "b") (Expr.consArr (Expr.byName "c") Expr.nilArr))
-- round_046 array_join(array(a,b,c), '|', '<NULL>')
noncomputable def a046 : Expr (Row S3s) String :=
  Expr.arrayJoin arr3s "|" (some "<NULL>")
-- round_048 array_position(array(a,b,c), 7)  (elements are Option Int)
noncomputable def a048 : Expr (Row S3i) (Option Nat) :=
  Expr.arrayPosition arr3i (Expr.lit (some 7))
-- round_093 array_repeat: count is typed Nat, but the source count is an
-- Int column (pmod(b,5)) with no Int->Nat feed -> OUT (model arity-type gap).
-- round_099 array_insert(array(a,c), 2, b) then join
noncomputable def a099 : Expr (Row S3s) String :=
  Expr.arrayJoin
    (Expr.arrayInsert
      (Expr.consArr (Expr.byName "a") (Expr.consArr (Expr.byName "c") Expr.nilArr))
      2 (Expr.byName "b"))
    "|" (some "<NULL>")
-- round_035 months_between(make_date(...), make_date(...))  -> Rat (exact)
noncomputable def d035 : Expr (Row Sdate2) Rat :=
  Expr.monthsBetween (Expr.byName "b") (Expr.byName "a")
-- round_024 like(a, '%a_b%')
noncomputable def s024 : Expr (Row Sa_s) Bool :=
  Expr.like (Expr.byName "a") (Expr.lit "%a_b%") '\\'

-- ===== batch 5: 4-col rounds (skeleton4 exists) =====

abbrev S4i : Schema := [⟨"a", Int⟩, ⟨"b", Int⟩, ⟨"c", Int⟩, ⟨"d", Int⟩]
abbrev Selt : Schema :=
  [⟨"a", Int⟩, ⟨"b", String⟩, ⟨"c", String⟩, ⟨"d", String⟩]

-- round_049 arrays_overlap(array(a,b), array(c,d))
noncomputable def a049 : Expr (Row S4i) Bool :=
  Expr.arraysOverlap
    (Expr.consArr (Expr.byName "a") (Expr.consArr (Expr.byName "b") Expr.nilArr))
    (Expr.consArr (Expr.byName "c") (Expr.consArr (Expr.byName "d") Expr.nilArr))

-- round_074 size(array_except(array(a,b), array(c,d)))
noncomputable def a074 : Expr (Row S4i) Nat :=
  Expr.compose
    (Expr.arrayExcept
      (Expr.consArr (Expr.byName "a") (Expr.consArr (Expr.byName "b") Expr.nilArr))
      (Expr.consArr (Expr.byName "c") (Expr.consArr (Expr.byName "d") Expr.nilArr)))
    Expr.size

-- round_047 elt(a, b, c, d) = when a=1 then b, a=2 then c, a=3 then d else null
noncomputable def a047 : Expr (Row Selt) String :=
  Expr.when (Expr.eq (Expr.byName "a") (Expr.lit 1)) (Expr.byName "b")
    (Expr.when (Expr.eq (Expr.byName "a") (Expr.lit 2)) (Expr.byName "c")
      (Expr.when (Expr.eq (Expr.byName "a") (Expr.lit 3)) (Expr.byName "d")
        Expr.null))

-- ===== batch 6: newly openable (Int->String cast, ceil, Int-count repeat) =====

-- round_082 ceil(a / 7)  =  cast Int->Rat, exact Rat division, then ceil
noncomputable def r082 : Expr (Row Sa_i) Int :=
  Expr.compose
    (Expr.div (Expr.compose (Expr.byName "a") (Expr.cast : Expr Int Rat))
      (Expr.lit 7))
    Expr.ceil

-- round_093 array_join(array_repeat(a, pmod(b,5)), '|', '<NULL>')
noncomputable def r093 : Expr (Row Ssi) String :=
  Expr.arrayJoin
    (Expr.arrayRepeat (Expr.byName "a") (Expr.mod (Expr.byName "b") (Expr.lit 5)))
    "|" (some "<NULL>")

-- round_054 lower(conv(pmod(a,65536), 10, 16))  (cast Int->String into conv)
noncomputable def r054 : Expr (Row Sa_i) String :=
  Expr.compose
    (Expr.conv
      (Expr.compose (Expr.mod (Expr.byName "a") (Expr.lit 65536))
        (Expr.cast : Expr Int String))
      10 16)
    Expr.lower

-- ===== batch 7: the remaining IN rounds, written out individually =====

-- reify a named Int cell to its Option, then test null / not-null
noncomputable def isNul (name : ColName) {S : Schema} [FindCol S name Int] :
    Expr (Row S) Bool :=
  Expr.compose (Expr.consRow name (Expr.byName name) Expr.nilRow)
    (Expr.compose Expr.fst Expr.isNull)
noncomputable def isNotNul (name : ColName) {S : Schema} [FindCol S name Int] :
    Expr (Row S) Bool :=
  Expr.compose (Expr.consRow name (Expr.byName name) Expr.nilRow)
    (Expr.compose Expr.fst Expr.isNotNull)

-- round_022 equal_null(a, b)
noncomputable def r022 : Expr (Row Sab_i) Bool :=
  Expr.when (Expr.and (isNul "a") (isNul "b")) (Expr.lit true)
    (Expr.when (Expr.or (isNul "a") (isNul "b")) (Expr.lit false)
      (Expr.eq (Expr.byName "a") (Expr.byName "b")))

-- round_045 median3 = max(min(a,b), min(max(a,b), c))
noncomputable def r045 : Expr (Row S3i) Int :=
  Expr.greatest (Expr.least (Expr.byName "a") (Expr.byName "b"))
    (Expr.least (Expr.greatest (Expr.byName "a") (Expr.byName "b"))
      (Expr.byName "c"))

-- round_058 atleast_n_non_nulls(2, a, b, c)
noncomputable def r058 : Expr (Row S3i) Bool :=
  Expr.ge
    (Expr.add
      (Expr.add (Expr.when (isNotNul "a") (Expr.lit 1) (Expr.lit 0))
        (Expr.when (isNotNul "b") (Expr.lit 1) (Expr.lit 0)))
      (Expr.when (isNotNul "c") (Expr.lit 1) (Expr.lit 0)))
    (Expr.lit 2)

-- round_066 exists(array(a,b,c), x % 2 == 0)
noncomputable def r066 : Expr (Row S3i) Bool :=
  Expr.or (Expr.eq (Expr.mod (Expr.byName "a") (Expr.lit 2)) (Expr.lit 0))
    (Expr.or (Expr.eq (Expr.mod (Expr.byName "b") (Expr.lit 2)) (Expr.lit 0))
      (Expr.eq (Expr.mod (Expr.byName "c") (Expr.lit 2)) (Expr.lit 0)))

-- round_085 Kleene AND
noncomputable def r085 : Expr (Row S2b) Bool :=
  Expr.when
    (Expr.or (Expr.eq (Expr.byName "a") (Expr.lit false))
      (Expr.eq (Expr.byName "b") (Expr.lit false)))
    (Expr.lit false)
    (Expr.when
      (Expr.or
        (Expr.compose (Expr.consRow "a" (Expr.byName "a") Expr.nilRow)
          (Expr.compose Expr.fst Expr.isNull))
        (Expr.compose (Expr.consRow "b" (Expr.byName "b") Expr.nilRow)
          (Expr.compose Expr.fst Expr.isNull)))
      Expr.null (Expr.lit true))

-- round_088 size(array_remove(array(a,b,c), 0)) = count of elements ≠ 0
noncomputable def r088 : Expr (Row S3i) Int :=
  Expr.add
    (Expr.add (Expr.when (Expr.ne (Expr.byName "a") (Expr.lit 0)) (Expr.lit 1) (Expr.lit 0))
      (Expr.when (Expr.ne (Expr.byName "b") (Expr.lit 0)) (Expr.lit 1) (Expr.lit 0)))
    (Expr.when (Expr.ne (Expr.byName "c") (Expr.lit 0)) (Expr.lit 1) (Expr.lit 0))

-- remaining date functions (compose with the date primitive)
noncomputable def d013 : Expr (Row Sdate) Int :=
  Expr.compose (Expr.byName "a") Expr.weekOfYear
noncomputable def d017 : Expr (Row Sdate) Int :=
  Expr.compose (Expr.byName "a") Expr.quarter
noncomputable def d023 : Expr (Row Sdate) Int :=
  Expr.compose (Expr.byName "a") Expr.unixDate
noncomputable def d029 : Expr (Row Sdate) Int :=
  Expr.compose (Expr.byName "a") Expr.dayOfYear
noncomputable def d065 : Expr (Row Sdate) String :=
  Expr.compose (Expr.byName "a") Expr.monthName
noncomputable def d079 : Expr (Row Sdate) PlainDate :=
  Expr.addMonths (Expr.byName "a") (Expr.lit 12)

-- round_012 width_bucket(a, 0, 100, 10)  (cast Int->Rat into value)
noncomputable def s012 : Expr (Row Sa_i) Int :=
  Expr.widthBucket (Expr.compose (Expr.byName "a") (Expr.cast : Expr Int Rat))
    (Expr.lit 0) (Expr.lit 100) (Expr.lit 10)
-- round_059 format_number(a, 0)
noncomputable def s059 : Expr (Row Sa_i) String :=
  Expr.formatNumber (Expr.compose (Expr.byName "a") (Expr.cast : Expr Int Rat))
    (Expr.lit 0)
-- round_089 decode(encode(a, US-ASCII), US-ASCII)  (cast round trip)
noncomputable def s089 : Expr (Row Sa_s) String :=
  Expr.compose (Expr.byName "a")
    (Expr.compose (Expr.cast : Expr String ByteArray)
      (Expr.cast : Expr ByteArray String))

end UDFScopeCheck
