import LeanDBProof.Basic.Data

namespace LeanDBProof

-- `PlainDate` (Std.Time, proleptic Gregorian) is the modelled `DateType`
-- column. Date builtins live in `Domain/Date.lean`; only the type name
-- is opened here.
open Std.Time (PlainDate)

/-! ## 5.5. Expr: column-expression layer

  `Expr α β` is a symbolic column expression consuming a value of type `α`
  and producing a value of type `β`. It matches the abstraction of Spark's
  `Column` type at the user API level.

  The constructors are grouped thematically under `── <group> ──` banner
  comments, and `runExpr`'s clauses mirror the same order:
    - core combinators (identity, constants, composition, products)
    - column access & row building (`col`, `nilRow`/`consRow`)
    - null handling & conditional (null, isNull/isNotNull, coalesce, when)
    - comparison & boolean logic (eq…le over `[BEq]`/`[Ord]`; and/or/not)
    - numeric (arithmetic, cast, rounding, Real sqrt/log, integer/bitwise)
    - string (basics, Lean-core renders, P6 byte/encoding, Tier-2)
    - date (`PlainDate` extractors and arithmetic, UDF)
    - array (Table-3 `List β` vocabulary; `List (Option β)` builder layer)
    - Database aggregators (count, sum, …, envelopes, collectAll) — used
      as `DFOp.agg` arguments, mirroring how `F.count`, `F.sum` are
      Column values in Spark
    - opaque function escape hatch `udf` with a name tag — reserved for
      modelling Python UDFs (paper's P2)
-/

/-! ### Castable typeclass

  `Castable α β` carries one operation: `cast : α → β`. It captures
  PySpark's `col.cast(<type>)` *value* type conversion as a separate
  concept from `Expr` itself. The `Expr.cast` constructor (added in
  the `Expr` inductive below) is the one ctor for *all* cast
  directions; the actual conversion logic lives in
  `Castable` instances. Adding a new cast direction = adding a new
  instance, with **no change** to `Expr` or `runExpr`.

  This separation also keeps `runExpr` small: only one match arm
  handles cast, regardless of how many directions exist.

  (PySpark's `F.lit(None).cast(...)` idiom for typed null literals is
  separately covered by `Expr.null`. PySpark's `F.lit(<value>).cast`
  for typed value literals is covered by `Expr.lit`. This typeclass
  is only for *value* type conversion of column data — the two
  catalog entries that have a genuine `col.cast(...)` somewhere.)
-/

class Castable (α β : Type) where
  cast : α → β

/-! Castable instances, in two groups:

  * **Numeric widening tower** — total, lossless, up
    `Nat → Int → Rat → Real` (plus the `Int → Int` "widen to long"
    identity, since the project models `IntegerType` and `LongType`
    both as unbounded `Int`). `Real`-targeting casts are
    `noncomputable` because `ℝ` is.
  * **String / binary** — `String ↔ ByteArray` encode / decode and
    `Int → String`.

  Adding a cast direction is just an instance; `Expr.cast` and
  `runExpr` never change. -/

-- Numeric widening tower (PySpark `col.cast('long'/'decimal'/'double')`).
instance : Castable Int Int where cast := id
instance : Castable Nat Int where cast := fun n => (n : Int)
instance : Castable Nat Rat where cast := fun n => (n : Rat)
instance : Castable Int Rat where cast := fun n => (n : Rat)
noncomputable instance : Castable Nat Real where cast := fun n => (n : Real)
noncomputable instance : Castable Int Real where cast := fun n => (n : Real)
noncomputable instance : Castable Rat Real where cast := fun q => (q : Real)

-- String / binary casts.
/-- `col.cast('binary')`: UTF-8 encode (e.g. before `F.base64`). -/
instance : Castable String ByteArray where
  cast := String.toByteArray
/-- `F.decode(bytes, 'utf-8')`: UTF-8 decode, the inverse of the encode
    above. Invalid UTF-8 → `""` (gap vs Spark error/null); valid
    round-trips are exact. -/
instance : Castable ByteArray String where
  cast := fun b => (String.fromUTF8? b).getD ""
/-- `col.cast('string')`: decimal rendering of an integer, so an `Int`
    column can feed string builtins (`conv`, `sequence` → `array_join`). -/
instance : Castable Int String where
  cast := toString

inductive Expr : Type → Type → Type 1 where
  -- ── Core combinators ──────────────────────────────────────────────────
  -- Identity & composition
  | id      {α : Type} : Expr α α
  | lit   {α β : Type} (v : β) : Expr α β
  | compose {α β γ : Type} (e : Expr α β) (f : Expr β γ) : Expr α γ
  -- Product intro / elim. `pair` runs two sub-Exprs over a shared
  -- input and tuples their results; `fst` / `snd` project a product
  -- input. These are the structural combinators that let a binary
  -- (two-column) UDF ↔ builtin pair be stated as a single
  -- `Expr (α × β) γ` whose pointwise equivalence lives over the
  -- product input, then lifted onto a row by `pair`-ing two
  -- `byName` reads.
  | pair    {ρ α β : Type} (e1 : Expr ρ α) (e2 : Expr ρ β) :
      Expr ρ (α × β)
  | fst     {α β : Type} : Expr (α × β) α
  | snd     {α β : Type} : Expr (α × β) β
  -- ── Column access & row building ──────────────────────────────────────
  -- Named column access (via ColumnRef proof)
  | col     {RowSchema : Schema} {name : ColName} {ColType : Type}
      (colRef : ColumnRef RowSchema name ColType) :
      Expr (Row RowSchema) ColType
  -- Generic N-arity row builder (PySpark `F.struct` analogue).
  -- `nilRow` is the empty row; `consRow` prepends a `(name, β)` cell
  -- whose value is `runExpr e input` to a tail row built by `rest`.
  -- Choice X semantics: outer Option is always `some` (row always
  -- built), and `runExpr e input : Option β` flows directly into the
  -- cell — null is captured at the cell level, never at the row
  -- level. PySpark/SQL-faithful: aggregations always produce a row,
  -- even for empty input; null shows up only in fields.
  --
  -- Examples:
  --   • 0-field: `nilRow`
  --   • 1-field (replaces `singletonRow`): `consRow n e nilRow`
  --   • 2-field: `consRow n1 e1 (consRow n2 e2 nilRow)`
  --   • N-field: chain of `consRow` ending in `nilRow`
  | nilRow      {α : Type} :
      Expr α (Row [])
  | consRow     {α β : Type} {schema : Schema} (name : ColName)
      (e : Expr α β) (rest : Expr α (Row schema)) :
      Expr α (Row (⟨name, β⟩ :: schema))
  -- ── Null handling & conditional ───────────────────────────────────────
  -- Typed null literal (PySpark `F.lit(None).cast(<type>)`).
  | null      {α β : Type} : Expr α β
  -- Null / Option handling
  | isNull       {α : Type} : Expr (Option α) Bool
  | isNotNull    {α : Type} : Expr (Option α) Bool
  -- `coalesce lhs rhs`: returns `lhs`'s value if non-null, else
  -- `rhs`'s value. Mirrors PySpark `F.coalesce(*cols)` for the
  -- binary case — both sides are sub-Exprs; the outer `Option`
  -- result from `runExpr` IS the nullability (Universal Option
  -- Lift), so the fallback is `Option.orElse`-style.
  | coalesce     {α β : Type} (lhs rhs : Expr α β) : Expr α β
  -- Conditional: PySpark's `when(cond, then).otherwise(else)`. Both
  -- branches are evaluated by `runExpr` since it is a total function;
  -- the result is the appropriate branch's value selected by `cond`.
  | when {α β : Type}
      (cond : Expr α Bool) (thenE elseE : Expr α β) : Expr α β
  -- ── Comparison & boolean logic ────────────────────────────────────────
  -- Two-column comparison. Pattern mirrors `add` / `sub`: two
  -- sub-Exprs of the same input, same output type, returning Bool.
  -- `eq` / `ne` use `[BEq β]` rather than `[DecidableEq β]` to match
  -- the kernel-level boolean equality used by `runExpr`.
  | eq  {α β : Type} [BEq β]
            (lhs rhs : Expr α β) : Expr α Bool
  | ne  {α β : Type} [BEq β]
            (lhs rhs : Expr α β) : Expr α Bool
  | gt  {α β : Type} [Ord β]
            (lhs rhs : Expr α β) : Expr α Bool
  | lt  {α β : Type} [Ord β]
            (lhs rhs : Expr α β) : Expr α Bool
  | ge  {α β : Type} [Ord β]
            (lhs rhs : Expr α β) : Expr α Bool
  | le  {α β : Type} [Ord β]
            (lhs rhs : Expr α β) : Expr α Bool
  -- Boolean logic (composition inside Expr)
  | and     {α : Type} (e f : Expr α Bool) : Expr α Bool
  | or      {α : Type} (e f : Expr α Bool) : Expr α Bool
  | not     : Expr Bool Bool
  -- ── Numeric ───────────────────────────────────────────────────────────
  -- Math binary operations. Each takes two sub-Exprs producing
  -- the same output type `β` from a common input type `α`. Generic
  -- over the relevant algebraic typeclass — Nat / Rat / Real and
  -- any other type satisfying the class are all covered.
  --   `sub` / `div` / `mod` semantics depend on the typeclass
  --   instance: e.g. `Nat.sub` saturates while `Rat.sub` does not;
  --   `Nat.div` is floor division while `Rat.div` is exact field
  --   division.
  | add     {α β : Type} [Add β]
              (lhs rhs : Expr α β) : Expr α β
  | sub     {α β : Type} [Sub β]
              (lhs rhs : Expr α β) : Expr α β
  | mul     {α β : Type} [Mul β]
              (lhs rhs : Expr α β) : Expr α β
  | div     {α β : Type} [Div β]
              (lhs rhs : Expr α β) : Expr α β
  | mod     {α β : Type} [Mod β]
              (lhs rhs : Expr α β) : Expr α β
  | least   {α β : Type} [Min β]
              (lhs rhs : Expr α β) : Expr α β
  | greatest   {α β : Type} [Max β]
              (lhs rhs : Expr α β) : Expr α β
  -- cast: value type conversion (PySpark `col.cast(<type>)`). One
  -- ctor for every cast direction; the per-direction logic lives in
  -- `Castable` instances above, so adding a direction needs no
  -- change here or in `runExpr`.
  | cast      {α β : Type} [Castable α β] : Expr α β
  -- Real (mathlib) unary primitives. Used by stddev/corr/regr_r2/
  -- skewness/log Decomp corollaries that need *exact* (non-IEEE) sqrt
  -- and log to state and prove the decomposition relation as `=`.
  -- Mathlib's `Real.sqrt` and `Real.log` are noncomputable (mapping
  -- negatives to 0 / non-positives to 0 by convention), so adding
  -- them forces `runExpr` and downstream `runDFOp`/`runPipeline` to
  -- be `noncomputable`.
  | sqrtR        : Expr Real Real
  | logR         : Expr Real Real
  -- `F.ceil` / `F.floor` / `F.round`: round a rational/real to an
  -- integer (Spark `ceil`/`floor` return integral; `round` to nearest,
  -- modelled at 0 decimals). Generic over the model's float types
  -- (`Rat`, `Real`) via `[Ring] [LinearOrder] [FloorRing]`.
  | floor  {α : Type} [Ring α] [LinearOrder α] [FloorRing α] : Expr α Int
  | ceil   {α : Type} [Ring α] [LinearOrder α] [FloorRing α] : Expr α Int
  | round  {α : Type} [Ring α] [LinearOrder α] [FloorRing α] : Expr α Int
  -- `widthBucket`: PySpark `F.width_bucket(value, min, max, n)` —
  -- equi-width histogram bucket. `value<min → 0`, `value≥max → n+1`,
  -- reversed range (`min>max`) supported; `none` when `n=0` or
  -- `min=max` (Spark's null cases; NaN/∞ are unrepresentable in `Rat`).
  | widthBucket {α : Type} (value minE maxE : Expr α Rat)
                (numBuckets : Expr α Int) : Expr α Int
  -- P4 catalog extension: bounded-integer ops that *do* have an
  -- arbitrary-precision Lean correspondent on `Int` / `Nat`. The
  -- project keeps integer columns as Lean's unbounded `Int`, so
  -- these ctors delegate to the arbitrary-precision functions. For
  -- `gcd` / bitwise / `getbit` / `shiftright` the catalog UDF is
  -- itself Python's arbitrary-precision operator (e.g. `x & y`,
  -- `x >> 2`), so the match is *clean* on every `Int` input.
  -- `shiftLeftE`-style wrap and `factorial` overflow remain
  -- gaps: the operation is exposed, but Spark's 32-bit/Long
  -- bounding has no trigger in arbitrary precision.
  | bitwiseAnd    {α : Type} (x y : Expr α Int) : Expr α Int
  | bitwiseOr     {α : Type} (x y : Expr α Int) : Expr α Int
  | bitwiseXor    {α : Type} (x y : Expr α Int) : Expr α Int
  | bitwiseNot     : Expr Int Int
  -- getBit: bit `pos` of `x`, as `0`/`1` (matching the catalog UDF
  -- `(x >> pos) & 1`). `pos` is a sub-Expr so the one ctor covers
  -- both the constant-position and dynamic-position catalog entries.
  | getBit    {α : Type} (x pos : Expr α Int) : Expr α Int
  -- shiftLeft: arbitrary-precision `x * 2^n`. Diverges from Spark's
  -- 32-bit `F.shiftleft` on inputs that overflow 32 bits (gap).
  | shiftLeft (n : Nat) : Expr Int Int
  -- shiftRight: arithmetic right shift `Int.shiftRight` (= floored
  -- division by `2^n`); clean against `F.shiftright`.
  | shiftRight (n : Nat) : Expr Int Int
  | gcd       {α : Type} (x y : Expr α Int) : Expr α Int
  -- factorialE: `Nat.factorial` of the input read as a `Nat`.
  -- Diverges from Spark's `F.factorial` on negative inputs and on
  -- inputs > 20 (Long overflow), neither of which Lean's
  -- arbitrary-precision `Nat.factorial` rejects (gap).
  | factorial  : Expr Int Int
  -- `bitCount`: PySpark `F.bit_count` — population count (number of set
  -- bits) of a non-negative integer. Negative inputs are a gap (Spark
  -- counts within a fixed-width two's complement).
  | bitCount   : Expr Int Int
  -- ── String ────────────────────────────────────────────────────────────
  -- String operations. `substring` / `startsWith` / `endsWith` /
  -- `contains` / `replace` / `split` are ternary or binary,
  -- mirroring PySpark's `F.substring(str, pos, len)` /
  -- `F.startswith(str, prefix)` / etc. — every slot that Spark
  -- accepts as `ColumnOrName` is a sub-Expr here, so the same
  -- ctor covers column-vs-column AND column-vs-literal usage
  -- (the literal case is just `Expr.lit`).
  | substring    {α : Type} (s : Expr α String)
                 (start length : Expr α Nat) : Expr α String
  | upper        : Expr String String
  | lower        : Expr String String
  | trim         : Expr String String
  | startsWith   {α : Type} (s pref : Expr α String) : Expr α Bool
  | endsWith     {α : Type} (s suffix : Expr α String) : Expr α Bool
  | contains     {α : Type} (s needle : Expr α String) : Expr α Bool
  | replace      {α : Type} (s search repl : Expr α String) :
                 Expr α String
  | split        {α : Type} (s pattern : Expr α String) :
                 Expr α (List String)
  | concatString       {α : Type} (lhs rhs : Expr α String) : Expr α String
  -- concatWs: PySpark `F.concat_ws(sep, lhs, rhs)` joins the two
  -- parts with the literal separator `sep`, skipping null parts (a null
  -- part contributes neither its value nor a separator). All-null gives
  -- the empty string, not null. Ordinary `concatString` propagates `none`
  -- monadically; this null-skipping is the whole point.
  | concatWs {α : Type} (sep : String) (lhs rhs : Expr α String) : Expr α String
  -- Tier-1 catalog primitives backed directly by Lean core.
  -- `length`: PySpark `F.length` — number of characters (codepoints),
  -- distinct from `octetLength` (UTF-8 byte count). Total.
  | length     : Expr String Int
  -- `chr`: PySpark `F.chr` — the code point `n % 256` as a one-char
  -- string (Spark wraps `n` into a byte). Total.
  | chr        : Expr Int String
  -- `bin`: PySpark `F.bin` — base-2 string of a non-negative integer
  -- (no leading zeros). Negative inputs diverge from Spark's 64-bit
  -- two's-complement rendering (gap), mapping to "0" here.
  | bin        : Expr Int String
  -- P6 ctors (heavyweight primitives). UTF-8 byte / encoding string
  -- ops plus a numeric bucketer; the obstacle was always the Lean
  -- primitive, not the UDF proof. These nine reuse Lean-core
  -- `String.toUTF8` / `String.take` / `Char` arithmetic and a
  -- hand-written base64 encoder and Levenshtein DP. The four
  -- crypto / regex entries (md5 / sha2 / crc32 / regexp_extract)
  -- need a separate engineering effort and stay documented gaps.
  | octetLength : Expr String Int
  | bitLength : Expr String Int
  | ascii : Expr String Int
  | hex : Expr String String
  -- `F.base64` in PySpark takes `BinaryType` only — encoding a
  -- String requires explicit `col.cast('binary')` first. Mirror
  -- that here by typing the input as `ByteArray`; the catalog
  -- composite for a String column is
  --   `Expr.compose (Expr.cast : Expr String ByteArray) Expr.base64`.
  | base64 : Expr ByteArray String
  | repeat {α : Type} (s : Expr α String) (n : Expr α Int) : Expr α String
  | overlay {α : Type} (src repl : Expr α String)
             (pos len : Expr α Nat) : Expr α String
  | levenshtein {α : Type} (a b : Expr α String) : Expr α Int
  -- Tier-2 string / number primitives (semantics verified against
  -- Spark SQL sources).
  -- `quote`: PySpark `F.quote` — wrap in single quotes, escaping each
  -- inner `'` as `\'`.
  | quote      : Expr String String
  -- `findInSet`: PySpark `F.find_in_set(str, list)` — 1-based position
  -- of `str` in the comma-separated `list`; `0` if absent or if `str`
  -- itself contains a comma.
  | findInSet  {α : Type} (str strList : Expr α String) : Expr α Int
  -- `translate`: PySpark `F.translate(input, from, to)`. Logic in
  -- `String.translate` (unmatched-in-`to` chars deleted, first `from`
  -- occurrence wins).
  | translate  {α : Type} (input matching replace : Expr α String) :
      Expr α String
  -- `lpad` / `rpad`: PySpark `F.lpad` / `F.rpad` — pad to `len` with the
  -- repeated `pad` string, truncating to `len` if longer. Logic in
  -- `String.lpad` / `String.rpad`.
  | lpad       {α : Type} (s : Expr α String) (len : Expr α Nat)
               (pad : Expr α String) : Expr α String
  | rpad       {α : Type} (s : Expr α String) (len : Expr α Nat)
               (pad : Expr α String) : Expr α String
  -- `locate`: PySpark `F.locate(substr, str, pos)` — 1-based position
  -- of `substr` in `str` at/after the 1-based `pos`; `0` if not found.
  | locate     {α : Type} (substr s : Expr α String) (pos : Expr α Nat) :
      Expr α Int
  -- `like`: PySpark `F.like(str, pattern, esc)` — SQL LIKE, whole-string
  -- anchored (`%` any run, `_` one char, `esc` escapes). Logic in
  -- `matchLike`.
  | like       {α : Type} (s pat : Expr α String) (esc : Char) :
      Expr α Bool
  -- `conv`: PySpark `F.conv(num, fromBase, toBase)` — base conversion.
  -- Logic in `String.conv` (64-bit-unsigned wrap is a documented gap).
  | conv       {α : Type} (num : Expr α String)
               (fromBase : Nat) (toBase : Int) : Expr α String
  -- `urlEncode`: PySpark `F.url_encode` (Java URLEncoder / form). Logic
  -- in `String.urlEncode`.
  | urlEncode  : Expr String String
  -- `formatNumber`: PySpark `F.format_number(value, d)` — thousands
  -- commas + `d` decimals, half-up. Logic in `String.formatNumber`.
  | formatNumber {α : Type} (value : Expr α Rat) (d : Expr α Nat) :
      Expr α String
  -- ── Date ──────────────────────────────────────────────────────────────
  -- Date layer (UDF). `PlainDate` is the modelled `DateType`; logic in
  -- `Domain/Date.lean`, verified against Spark. Unary extractors consume
  -- a `PlainDate` directly (like `upper`/`octetLength`); multi-input ones
  -- take sub-Exprs over a shared input `α`.
  -- `F.year` / `F.month` / `F.quarter` / `F.dayofyear` / `F.weekofyear`.
  | year       : Expr PlainDate Int
  | month      : Expr PlainDate Int
  | quarter    : Expr PlainDate Int
  | dayOfYear  : Expr PlainDate Int
  | weekOfYear : Expr PlainDate Int
  -- `F.dayofweek` (Sun=1…Sat=7) / `F.weekday` (Mon=0…Sun=6).
  | dayOfWeek  : Expr PlainDate Int
  | weekDay    : Expr PlainDate Int
  -- `F.unix_date`: days since 1970-01-01.
  | unixDate   : Expr PlainDate Int
  -- `F.last_day`: last day of the month.
  | lastDay    : Expr PlainDate PlainDate
  -- `F.monthname`: three-letter month abbreviation.
  | monthName  : Expr PlainDate String
  -- `F.trunc(date, fmt)`: truncate to year/quarter/month/week; unknown
  -- `fmt` → null.
  | trunc      (fmt : String) : Expr PlainDate PlainDate
  -- `F.next_day(date, name)`: next date strictly after, on the named
  -- weekday; unknown name → null.
  | nextDay    (dayName : String) : Expr PlainDate PlainDate
  -- `F.date_format(date, pattern)`: date-only pattern render (`yyyy-MM-dd`).
  | dateFormat (pattern : String) : Expr PlainDate String
  -- `F.date_add` / `F.date_sub`: shift a date by an integer day count.
  | dateAdd {α : Type} (d : Expr α PlainDate) (n : Expr α Int) :
      Expr α PlainDate
  | dateSub {α : Type} (d : Expr α PlainDate) (n : Expr α Int) :
      Expr α PlainDate
  -- `F.datediff(end, start)`: day count `end - start`.
  | dateDiff {α : Type} (endDate startDate : Expr α PlainDate) :
      Expr α Int
  -- `F.make_date(y, m, d)`: build a date; invalid → null.
  | makeDate {α : Type} (y m d : Expr α Int) : Expr α PlainDate
  -- `F.add_months(date, n)`: end-of-month-preserving month shift.
  | addMonths {α : Type} (d : Expr α PlainDate) (n : Expr α Int) :
      Expr α PlainDate
  -- `F.months_between(end, start)`: fractional months, 8-decimal round.
  | monthsBetween {α : Type} (endDate startDate : Expr α PlainDate) :
      Expr α Rat
  -- ── Array ─────────────────────────────────────────────────────────────
  -- Two element conventions coexist: the Table-3 vocabulary below
  -- works over `List β` (non-null elements), while the literal /
  -- builder layer (`nilArr` onward) and `transform`'s output use
  -- `List (Option β)` (null elements preserved).
  -- List / array expressions (higher-order array vocabulary).
  --
  -- `filter` / `exists` / `forall` / `transform` now take the
  -- source array AND the per-element callback as sub-Exprs,
  -- mirroring PySpark's `F.filter(col, lambda x: …)` /
  -- `F.exists(col, lambda x: …)` / etc. where the lambda body is a
  -- `Column` expression on the element. The Lean analog is
  -- `Expr β Bool` (or `Expr β γ` for `transform`) — the element of
  -- type `β` flows into the callback's input slot via `runExpr`.
  --
  -- Null handling per Spark conventions:
  -- * `filter`: predicate returning `none` excludes the element
  --   (WHERE-NULL = false).
  -- * `exists`: predicate `none` treated as `false` (existence
  --   needs a definitive `true`).
  -- * `forall`: predicate `none` treated as `true` (universal
  --   vacuously satisfied on unknowns).
  -- * `transform`: per-element callback can produce `none`, so the
  --   output is `List (Option γ)` — element-level null is preserved
  --   per PySpark's array<T> semantics (T can be null).
  | size           {α : Type} : Expr (List α) Nat
  | filter        {α β : Type} (arr : Expr α (List β))
                   (p : Expr β Bool) : Expr α (List β)
  | exists        {α β : Type} (arr : Expr α (List β))
                   (p : Expr β Bool) : Expr α Bool
  | forall        {α β : Type} (arr : Expr α (List β))
                   (p : Expr β Bool) : Expr α Bool
  | transform     {α β γ : Type} (arr : Expr α (List β))
                   (f : Expr β γ) : Expr α (List (Option γ))
  -- `arrayContains` / `arrayPosition` / `slice` are binary/ternary,
  -- mirroring PySpark's `F.array_contains(col, value)` /
  -- `F.array_position(col, value)` / `F.slice(x, start, length)`
  -- where the second/third Spark slots accept `Column or {literal}`.
  | arrayContains      {α β : Type} [DecidableEq β]
                   (arr : Expr α (List β)) (needle : Expr α β) :
                   Expr α Bool
  -- Array operations (extension)
  | flatten        {α : Type} : Expr (List (List α)) (List α)
  | reverse       {α : Type} : Expr (List α) (List α)
  | slice         {α β : Type} (arr : Expr α (List β))
                   (start length : Expr α Nat) :
                   Expr α (List β)
  | concatArray        {α β : Type} (lhs rhs : Expr α (List β)) :
      Expr α (List β)
  | arrayDistinct      {α : Type} [DecidableEq α] : Expr (List α) (List α)
  -- `elementAt` mirrors PySpark `F.element_at(col, idx)`: returns the
  -- `idx`-th element (1-indexed; negative indexes count from the end,
  -- so `-1` is the last). Out-of-bounds returns `none` (= NULL).
  -- Subsumes the earlier `headOf`/`lastOf` ctors — `headOf arr` =
  -- `elementAt arr (lit 1)`, `lastOf arr` = `elementAt arr (lit (-1))`.
  | elementAt      {α β : Type} (arr : Expr α (List β))
                   (idx : Expr α Int) : Expr α (Option β)
  | arrayPosition        {α β : Type} [DecidableEq β]
                   (arr : Expr α (List β)) (needle : Expr α β) :
                   Expr α (Option Nat)
  -- Array layer (Tier-2 group C). Arrays are `List (Option β)`, so a
  -- literal `F.array(...)` keeps null elements — consistent with
  -- `transform`. All semantics verified against Spark.
  -- `nilArr` / `consArr`: PySpark `F.array(e1, …, en)` literal builder.
  | nilArr  {α β : Type} : Expr α (List (Option β))
  | consArr {α β : Type} (e : Expr α β) (rest : Expr α (List (Option β))) :
      Expr α (List (Option β))
  -- `arrayJoin`: PySpark `F.array_join(arr, sep[, nullReplacement])` —
  -- null elements skipped, or replaced when `nullReplacement` is given.
  | arrayJoin {α : Type} (arr : Expr α (List (Option String)))
      (sep : String) (nullReplacement : Option String) : Expr α String
  -- `arrayExcept`: PySpark `F.array_except` — distinct elements of `a1`
  -- not in `a2`.
  | arrayExcept {α β : Type} [DecidableEq β]
      (a1 a2 : Expr α (List (Option β))) : Expr α (List (Option β))
  -- `arrayRepeat`: PySpark `F.array_repeat(elem, n)` — `elem` (possibly
  -- null) repeated `n` times.
  | arrayRepeat {α β : Type} (elem : Expr α β) (n : Expr α Int) :
      Expr α (List (Option β))
  -- `arrayInsert`: PySpark `F.array_insert(arr, pos, value)` — 1-based
  -- insert; negative `pos` counts from the end; out-of-range pads nulls.
  -- Logic in `arrayInsertImpl`.
  | arrayInsert {α β : Type} (arr : Expr α (List (Option β)))
      (pos : Int) (value : Expr α β) : Expr α (List (Option β))
  -- `arraysOverlap`: PySpark `F.arrays_overlap` — 3-valued: `some true`
  -- if a non-null element is shared, `none` (SQL NULL) if no overlap but
  -- a null is present, else `some false`.
  | arraysOverlap {α β : Type} [DecidableEq β]
      (a1 a2 : Expr α (List (Option β))) : Expr α Bool
  -- `arrayCompact`: PySpark `F.array_compact` — drop null elements.
  | arrayCompact {α β : Type} (arr : Expr α (List (Option β))) :
      Expr α (List β)
  -- `sequence`: PySpark `F.sequence(start, stop, step)` — inclusive
  -- integer range; `step = 0` yields `[]`. Logic in `seqImpl`.
  | sequence {α : Type} (start stop step : Expr α Int) :
      Expr α (List (Option Int))
  -- ── Database aggregators ──────────────────────────────────────────────
  -- Database aggregators (consume a Database, Spark's F.count / F.sum
  -- style). The per-column variants identify the input column by name;
  -- `FindCol` synthesises the underlying `ColumnRef` proof.
  | countAll     {RowSchema : Schema} : Expr (Database RowSchema) Nat
  -- Polymorphic aggregators. The required typeclass picks out the
  -- algebra needed: `[AddCommMonoid α]` for `sum`, `[CommMonoid α]`
  -- for `product`, `[Min α]`/`[Max α]` for `min`/`max`. Nat, Rat,
  -- Int, Real all satisfy these — one primitive serves all numeric
  -- column types.
  | sum      {RowSchema : Schema} (name : ColName) {α : Type}
      [AddCommMonoid α] [FindCol RowSchema name α] :
      Expr (Database RowSchema) α
  -- sumDistinct: Σ over the *distinct* non-null values of a column
  -- (PySpark `F.sum_distinct`). Same algebra as `sum`, but `dedup`s
  -- the non-null values first; reuses the `distinctLengthSum` shape.
  -- Total (always wraps `some`): identity on empty / all-null is `0`.
  | sumDistinct {RowSchema : Schema} (name : ColName) {α : Type}
      [AddCommMonoid α] [DecidableEq α] [FindCol RowSchema name α] :
      Expr (Database RowSchema) α
  -- mode: most frequent non-null value (PySpark `F.mode(col, True)`).
  -- `deterministic=True` semantics: on a frequency tie Spark returns the
  -- *lowest* value, so this needs `[LinearOrder α]` (not just
  -- `DecidableEq`) to break ties by `min`. Returns `none` on empty /
  -- all-null input. Faithful for the catalog's int / bool mode rounds;
  -- the doc's collation caveat only affects some STRING collations,
  -- which are out of scope here.
  | mode {RowSchema : Schema} (name : ColName) {α : Type}
      [LinearOrder α] [FindCol RowSchema name α] :
      Expr (Database RowSchema) α
  | product  {RowSchema : Schema} (name : ColName) {α : Type}
      [CommMonoid α] [FindCol RowSchema name α] :
      Expr (Database RowSchema) α
  -- min/max: partial aggregators returning `none` on empty/all-null
  -- input, else `some` of the fold over non-null values. Generic over
  -- `[LinearOrder α]` so they cover `Nat`, `Rat`, `Real`, and any other
  -- linearly-ordered type. The decomposition lemmas in `Lemma/Decomp.lean`
  -- close via `Database.groupBy_fold1_op_eq` (assoc+comm `op`) using
  -- mathlib's `Std.Associative`/`Std.Commutative` instances for `min`
  -- and `max` under `LinearOrder`.
  | min      {RowSchema : Schema} (name : ColName) {α : Type}
      [LinearOrder α] [FindCol RowSchema name α] :
      Expr (Database RowSchema) α
  | max      {RowSchema : Schema} (name : ColName) {α : Type}
      [LinearOrder α] [FindCol RowSchema name α] :
      Expr (Database RowSchema) α
  | countDistinct
      {RowSchema : Schema} (name : ColName) {ColType : Type}
      [DecidableEq ColType] [FindCol RowSchema name ColType] :
      Expr (Database RowSchema) Nat
  -- avg: exact field division (returns `none` on empty). Generic
  -- over `[Field α]` so it covers `Rat`, `Real`, and any other exact
  -- field. Excludes `Nat` (no field). The recombine in Decomp
  -- decomposition is weighted-average and the relation is interval
  -- (R-int).
  | avg      {RowSchema : Schema} (name : ColName) {α : Type}
      [Field α] [FindCol RowSchema name α] :
      Expr (Database RowSchema) α
  -- median: middle element of the non-null values sorted ascending.
  -- For odd count `n = 2k+1`, returns the element at index `k`.
  -- For even count `n = 2k`, returns the average of elements at
  -- indices `k-1` and `k` (PySpark `F.median` semantics). Returns
  -- `none` on empty / all-null input. Generic over
  -- `[Field α] [LinearOrder α]` — covers `Rat` and `Real` (the
  -- two field-with-linear-order types in the model).
  | median   {RowSchema : Schema} (name : ColName) {α : Type}
      [Field α] [LinearOrder α] [FindCol RowSchema name α] :
      Expr (Database RowSchema) α
  -- cutoff: top-fraction threshold (paper's `cutoff(X, p)`).
  -- Sort the non-null values descending; return the value at 0-indexed
  -- position `k = floor(p · |vals|)`. Returns `none` on empty input or
  -- when `k ≥ |vals|` (only happens at `p ≥ 1`). Concretely:
  -- `cutoff(X, p) = sorted_desc(X)[k]`, the (k+1)-th largest. Then
  -- `|{x ∈ X : x ≥ cutoff}| ≥ k + 1`. Decomposition is R-ge: global
  -- cutoff ≥ min over per-group cutoffs.
  | cutoff   {RowSchema : Schema} (name : ColName) (p : Rat)
      [FindCol RowSchema name Rat] :
      Expr (Database RowSchema) Rat
  -- Two-column generic sum-aggregator: Σ f(x, y) over rows where both
  -- `xName : α` and `yName : β` cells are non-null. Generic over column
  -- types `α`/`β` and an additive-commutative-monoid output `γ` so the
  -- same primitive serves both Nat-typed (`regr_count`, …) and
  -- Rat/Real-typed (`Σ x²`, `Σ x·y` for variance/stddev/corr/covar/regr)
  -- sufficient-stats. Both cells must be present and non-null for the
  -- row to contribute; skip-null semantics matches Spark's regr_*.
  -- Identity on empty / all-null is `0`, so wraps with `some` (never
  -- returns null).
  | pairwiseAgg
      {RowSchema : Schema} (xName yName : ColName)
      {α β γ : Type} [AddCommMonoid γ]
      [FindCol RowSchema xName α] [FindCol RowSchema yName β]
      (f : α → β → γ) :
      Expr (Database RowSchema) γ
  -- Boolean column reducers: all (logical AND, identity = true) and any
  -- (logical OR, identity = false).
  | boolAnd      {RowSchema : Schema} (name : ColName)
      [FindCol RowSchema name Bool] :
      Expr (Database RowSchema) Bool
  | boolOr      {RowSchema : Schema} (name : ColName)
      [FindCol RowSchema name Bool] :
      Expr (Database RowSchema) Bool
  -- Bitwise reductions on a `Nat` column. SQL `BIT_AND`, `BIT_OR`,
  -- `BIT_XOR` semantics: the binary op is associative+commutative; the
  -- aggregator returns `none` on empty/all-null input (no neutral element
  -- in `Nat` for AND; for OR/XOR the neutral is 0 but Spark returns null
  -- when every value is null). Decomposes via `groupBy` because the op
  -- is associative+commutative.
  | bitAnd   {RowSchema : Schema} (name : ColName)
      [FindCol RowSchema name Nat] :
      Expr (Database RowSchema) Nat
  | bitOr    {RowSchema : Schema} (name : ColName)
      [FindCol RowSchema name Nat] :
      Expr (Database RowSchema) Nat
  | bitXor   {RowSchema : Schema} (name : ColName)
      [FindCol RowSchema name Nat] :
      Expr (Database RowSchema) Nat
  | collectList
      {RowSchema : Schema} (name : ColName) {ColType : Type}
      [FindCol RowSchema name ColType] :
      Expr (Database RowSchema) (List ColType)
  | collectSet
      {RowSchema : Schema} (name : ColName) {ColType : Type}
      [DecidableEq ColType] [FindCol RowSchema name ColType] :
      Expr (Database RowSchema) (List ColType)
  -- Sum of String.length over the *distinct* non-null values of a String
  -- column. Used by the `listagg_distinct_*_distinct_length_recombine`
  -- catalog item: aggregator = `Σ_{x ∈ set(D), x ≠ null} |x|`. Identity
  -- on empty / all-null is `0`, so wraps with `some` (never returns null).
  | distinctLengthSum
      {RowSchema : Schema} (name : ColName)
      [FindCol RowSchema name String] :
      Expr (Database RowSchema) Nat
  -- Listagg: concatenate non-null String column values with a separator.
  -- Empty / all-null input returns `none` (Spark NULL semantics).
  -- Non-empty: `some (String.intercalate sep tokens)`.
  | listagg
      {RowSchema : Schema} (name : ColName)
      [FindCol RowSchema name String] (sep : String) :
      Expr (Database RowSchema) String
  -- Count of non-null values in a column. Total (always wraps `some`).
  | count
      {RowSchema : Schema} (name : ColName) {α : Type}
      [FindCol RowSchema name α] :
      Expr (Database RowSchema) Nat
  -- Count of `true` values in a Bool column (Spark `COUNT_IF`). Total
  -- (always wraps `some`); null values don't contribute (treated as
  -- non-true via `skipNullColumn`).
  | countIf
      {RowSchema : Schema} (name : ColName)
      [FindCol RowSchema name Bool] :
      Expr (Database RowSchema) Nat
  -- Numeric histogram (Spark `HISTOGRAM_NUMERIC`). The catalog item
  -- only constrains *mass conservation* (Σ bin counts = #non-null),
  -- not the bin centers themselves (which are data-dependent).  Our
  -- `runExpr` uses a trivial single-bin implementation that assigns
  -- all non-null values to bin `(0, n)`, giving Σ bin counts = n by
  -- construction. The `numBuckets` parameter is for catalog
  -- faithfulness; the impl ignores it.
  | histogramNumeric
      {RowSchema : Schema} (name : ColName) (numBuckets : Nat)
      {α : Type} [Zero α] [FindCol RowSchema name α] :
      Expr (Database RowSchema) (List (α × Nat))
  -- max_by tie envelope: emits `(O, T)` where O = max of the ord
  -- column (skipping null ord), T = the list of non-null val values
  -- at rows whose ord equals O. Returns `none` if every ord is null.
  -- Used by `max_by_bounded_grouped_tie_value_envelope`.
  | maxByEnvelope
      {RowSchema : Schema} (valName ordName : ColName)
      {α β : Type} [LinearOrder β] [DecidableEq β]
      [FindCol RowSchema valName α]
      [FindCol RowSchema ordName β] :
      Expr (Database RowSchema) (β × List α)
  -- min_by tie envelope: mirror of `maxByEnvelope` for `min`.
  | minByEnvelope
      {RowSchema : Schema} (valName ordName : ColName)
      {α β : Type} [LinearOrder β] [DecidableEq β]
      [FindCol RowSchema valName α]
      [FindCol RowSchema ordName β] :
      Expr (Database RowSchema) (β × List α)
  | collectAll   {RowSchema : Schema} :
      Expr (Database RowSchema) (Database RowSchema)
  -- ── Opaque UDF escape hatch ───────────────────────────────────────────
  -- Opaque UDF with a name tag (UDF's UDF side; name is metadata only).
  -- The body returns `Option β`: under the universal Option lift a UDF
  -- can itself produce null (Spark UDFs are nullable). A total UDF is
  -- the special case `fun x => some (g x)`; `runExpr` emits the body's
  -- `Option` directly, so the function controls output nullness.
  | udf          {α β : Type} (name : String) (f : α → Option β) :
      Expr α β

/-- `F.array_insert` core over `List (Option β)`: 1-based insert,
    negative `pos` counts from the end, out-of-range pads with nulls. -/
def arrayInsertImpl {β : Type} (arr : List (Option β)) (pos : Int)
    (val : Option β) : List (Option β) :=
  let len := arr.length
  if pos > 0 then
    let i := pos.toNat - 1
    if i ≤ len then arr.take i ++ val :: arr.drop i
    else arr ++ List.replicate (i - len) none ++ [val]
  else if pos < 0 then
    let j : Int := (len : Int) + 1 + pos
    if j ≥ 0 then arr.take j.toNat ++ val :: arr.drop j.toNat
    else val :: (List.replicate (j.natAbs - 1) none ++ arr)
  else val :: arr

/-- `F.sequence` core: inclusive integer range from `start` to `stop`
    by `step`; `step = 0` yields `[]`. -/
def seqImpl (start stop step : Int) : List Int :=
  if step = 0 then []
  else if step > 0 then
    ((List.range (((stop - start) / step).toNat + 1)).map
      (fun i => start + step * i)).filter (· ≤ stop)
  else
    ((List.range (((start - stop) / (-step)).toNat + 1)).map
      (fun i => start + step * i)).filter (· ≥ stop)

/-- Semantics of Expr (monadic, returns `Option β`).

    Under the universal Option lift (D), every expression result is
    interpreted in the Option monad: `runExpr e x : Option β`. Null
    propagation through compositions follows automatically via
    `Option.bind`; per-case implementations use `do`-notation,
    `Option.map`, or wrap their result with `some` for total
    operations. Aggregators that may genuinely fail on empty/all-null
    input (avg/min/max) return `none` directly. -/
noncomputable def runExpr : {α β : Type} → Expr α β → α → Option β
  -- ── Core combinators ──────────────────────────────────────────────────
  | _, _, .id,             x => some x
  | _, _, .lit v,        _ => some v
  | _, _, .compose e f,    x => (runExpr e x).bind (runExpr f)
  | _, _, @Expr.pair _ _ _ e1 e2, x => do
      let a ← runExpr e1 x
      let b ← runExpr e2 x
      pure (a, b)
  | _, _, .fst,            p => some p.1
  | _, _, .snd,            p => some p.2
  -- ── Column access & row building ──────────────────────────────────────
  | _, _, .col colRef, row => Row.getCol colRef row
  | _, _, .nilRow,            _ => some ()
  | _, _, .consRow _ e rest,  x =>
      (runExpr rest x).map (fun r => (runExpr e x, r))
  -- ── Null handling & conditional ───────────────────────────────────────
  | _, _, .null,        _ => none
  | _, _, .isNull,         x => some x.isNone
  | _, _, .isNotNull,      x => some x.isSome
  | _, _, .coalesce lhs rhs, input =>
      match runExpr lhs input with
      | some v => some v
      | none   => runExpr rhs input
  | _, _, .when cond thenE elseE, x => do
      let c ← runExpr cond x
      if c then runExpr thenE x else runExpr elseE x
  -- ── Comparison & boolean logic ────────────────────────────────────────
  | _, _, @Expr.eq _ _ _ lhs rhs, input => do
      let a ← runExpr lhs input
      let b ← runExpr rhs input
      pure (a == b)
  | _, _, @Expr.ne _ _ _ lhs rhs, input => do
      let a ← runExpr lhs input
      let b ← runExpr rhs input
      pure (!(a == b))
  | _, _, @Expr.gt _ _ inst lhs rhs, input => do
      let a ← runExpr lhs input
      let b ← runExpr rhs input
      pure (@Ord.compare _ inst a b == Ordering.gt)
  | _, _, @Expr.lt _ _ inst lhs rhs, input => do
      let a ← runExpr lhs input
      let b ← runExpr rhs input
      pure (@Ord.compare _ inst a b == Ordering.lt)
  | _, _, @Expr.ge _ _ inst lhs rhs, input => do
      let a ← runExpr lhs input
      let b ← runExpr rhs input
      let cmp := @Ord.compare _ inst a b
      pure (cmp == Ordering.gt || cmp == Ordering.eq)
  | _, _, @Expr.le _ _ inst lhs rhs, input => do
      let a ← runExpr lhs input
      let b ← runExpr rhs input
      let cmp := @Ord.compare _ inst a b
      pure (cmp == Ordering.lt || cmp == Ordering.eq)
  | _, _, .and e f,        x => do
      let a ← runExpr e x
      let b ← runExpr f x
      pure (a && b)
  | _, _, .or  e f,        x => do
      let a ← runExpr e x
      let b ← runExpr f x
      pure (a || b)
  | _, _, .not,            x => some (Bool.not x)
  -- ── Numeric ───────────────────────────────────────────────────────────
  | _, _, @Expr.add _ _ _ lhs rhs,    x => do
      let a ← runExpr lhs x
      let b ← runExpr rhs x
      pure (a + b)
  | _, _, @Expr.sub _ _ _ lhs rhs,    x => do
      let a ← runExpr lhs x
      let b ← runExpr rhs x
      pure (a - b)
  | _, _, @Expr.mul _ _ _ lhs rhs,    x => do
      let a ← runExpr lhs x
      let b ← runExpr rhs x
      pure (a * b)
  | _, _, @Expr.div _ _ _ lhs rhs,    x => do
      let a ← runExpr lhs x
      let b ← runExpr rhs x
      pure (a / b)
  | _, _, @Expr.mod _ _ _ lhs rhs,    x => do
      let a ← runExpr lhs x
      let b ← runExpr rhs x
      pure (a % b)
  | _, _, @Expr.least _ _ _ lhs rhs,  x => do
      let a ← runExpr lhs x
      let b ← runExpr rhs x
      pure (min a b)
  | _, _, @Expr.greatest _ _ _ lhs rhs,  x => do
      let a ← runExpr lhs x
      let b ← runExpr rhs x
      pure (max a b)
  | _, _, @Expr.cast _ _ inst, x => some (@Castable.cast _ _ inst x)
  | _, _, .sqrtR,                 x => some (Real.sqrt x)
  | _, _, .logR,                  x => some (Real.log x)
  | _, _, @Expr.floor _ i1 i2 i3, x => some (@Int.floor _ i1 i2 i3 x)
  | _, _, @Expr.ceil _ i1 i2 i3, x  => some (@Int.ceil _ i1 i2 i3 x)
  | _, _, @Expr.round _ i1 i2 i3, x => some (@round _ i1 i2 i3 x)
  | _, _, .widthBucket v_e mn_e mx_e nb_e, x => do
      let v  ← runExpr v_e x
      let mn ← runExpr mn_e x
      let mx ← runExpr mx_e x
      let nb ← runExpr nb_e x
      if nb ≤ 0 ∨ mn = mx then none
      else if mn < mx then
        if v < mn then pure 0
        else if v ≥ mx then pure (nb + 1)
        else pure (((nb : Rat) * (v - mn) / (mx - mn)).floor + 1)
      else
        if v > mn then pure 0
        else if v ≤ mx then pure (nb + 1)
        else pure (((nb : Rat) * (mn - v) / (mn - mx)).floor + 1)
  -- P4 clauses: bounded-integer ops over arbitrary-precision
  -- `Int` / `Nat`.
  | _, _, .bitwiseAnd x_e y_e, input => do
      let a ← runExpr x_e input
      let b ← runExpr y_e input
      pure (Int.land a b)
  | _, _, .bitwiseOr x_e y_e, input => do
      let a ← runExpr x_e input
      let b ← runExpr y_e input
      pure (Int.lor a b)
  | _, _, .bitwiseXor x_e y_e, input => do
      let a ← runExpr x_e input
      let b ← runExpr y_e input
      pure (Int.xor a b)
  | _, _, .bitwiseNot,    input => some (-input - 1)
  | _, _, .getBit x_e pos_e, input => do
      let a ← runExpr x_e input
      let p ← runExpr pos_e input
      pure (if Int.testBit a p.toNat then 1 else 0)
  | _, _, .shiftLeft n,      input => some (Int.shiftLeft input n)
  | _, _, .shiftRight n,     input => some (Int.shiftRight input n)
  | _, _, .gcd x_e y_e, input => do
      let a ← runExpr x_e input
      let b ← runExpr y_e input
      pure (Int.ofNat (Int.gcd a b))
  | _, _, .factorial,     input => some (Int.ofNat (Nat.factorial input.toNat))
  | _, _, .bitCount, x => some (Int.ofNat (Nat.popCount x.toNat))
  -- ── String ────────────────────────────────────────────────────────────
  | _, _, .substring s start lengthE, input => do
      let str ← runExpr s input
      let pos ← runExpr start input
      let len ← runExpr lengthE input
      some (((str.drop pos).take len).toString)
  | _, _, .upper,                 x => some x.toUpper
  | _, _, .lower,                 x => some x.toLower
  | _, _, .trim,                  x => some x.trimAscii.toString
  | _, _, .startsWith s pref,     input => do
      let str ← runExpr s input
      let p   ← runExpr pref input
      some (str.startsWith p)
  | _, _, .endsWith s suffix,     input => do
      let str ← runExpr s input
      let suf ← runExpr suffix input
      some (str.endsWith suf)
  | _, _, .contains s needle,     input => do
      let str ← runExpr s input
      let n   ← runExpr needle input
      some (str.contains n)
  | _, _, .replace s search repl, input => do
      let str ← runExpr s input
      let sr  ← runExpr search input
      let rp  ← runExpr repl input
      some (str.replace sr rp)
  | _, _, .split s pattern,       input => do
      let str ← runExpr s input
      let p   ← runExpr pattern input
      some (str.splitOn p)
  | _, _, .concatString lhs rhs,        x => do
      let l ← runExpr lhs x
      let r ← runExpr rhs x
      pure (l ++ r)
  | _, _, .concatWs sep lhs rhs, x =>
      match runExpr lhs x, runExpr rhs x with
      | some l, some r => some (l ++ sep ++ r)
      | some l, none   => some l
      | none,   some r => some r
      | none,   none   => some ""
  | _, _, .length,   x => some (Int.ofNat x.length)
  | _, _, .chr,      x => some (String.singleton (Char.ofNat (x.toNat % 256)))
  | _, _, .bin,      x => some (String.ofList (Nat.toDigits 2 x.toNat))
  | _, _, .octetLength, x => some (Int.ofNat (String.toUTF8 x).size)
  | _, _, .bitLength,   x => some (Int.ofNat ((String.toUTF8 x).size * 8))
  | _, _, .ascii,       x =>
      some (Int.ofNat (((String.toUTF8 x).toList.head?.map UInt8.toNat).getD 0))
  | _, _, .hex,         x => some (String.toHexUpper x)
  | _, _, .base64,      bytes =>
      some (base64EncodeBytes bytes.toList)
  | _, _, .repeat s_e n_e, x => do
      let s ← runExpr s_e x
      let n ← runExpr n_e x
      pure (String.intercalate "" (List.replicate n.toNat s))
  | _, _, .overlay src_e repl_e pos_e len_e, x => do
      let s ← runExpr src_e x
      let r ← runExpr repl_e x
      let pos ← runExpr pos_e x
      let len ← runExpr len_e x
      let chars := s.toList
      pure (String.ofList (chars.take (pos - 1)) ++ r
            ++ String.ofList (chars.drop (pos - 1 + len)))
  | _, _, .levenshtein a_e b_e, x => do
      let s ← runExpr a_e x
      let t ← runExpr b_e x
      pure (Int.ofNat (String.levenshteinDist s t))
  | _, _, .quote, x => some ("'" ++ x.replace "'" "\\'" ++ "'")
  | _, _, .findInSet str_e list_e, x => do
      let s   ← runExpr str_e x
      let lst ← runExpr list_e x
      if s.contains ',' then pure 0
      else match (lst.splitOn ",").findIdx? (· == s) with
        | some i => pure (Int.ofNat i + 1)
        | none   => pure 0
  | _, _, .translate in_e m_e r_e, x => do
      let i ← runExpr in_e x
      let m ← runExpr m_e x
      let r ← runExpr r_e x
      pure (String.translate i m r)
  | _, _, .lpad s_e len_e pad_e, x => do
      let str ← runExpr s_e x
      let l   ← runExpr len_e x
      let p   ← runExpr pad_e x
      pure (String.lpad str l p)
  | _, _, .rpad s_e len_e pad_e, x => do
      let str ← runExpr s_e x
      let l   ← runExpr len_e x
      let p   ← runExpr pad_e x
      pure (String.rpad str l p)
  | _, _, .locate sub_e s_e pos_e, x => do
      let sub ← runExpr sub_e x
      let str ← runExpr s_e x
      let p   ← runExpr pos_e x
      pure (Int.ofNat (String.locate sub str p))
  | _, _, .like s_e p_e esc, x => do
      let s ← runExpr s_e x
      let p ← runExpr p_e x
      pure (matchLike esc p.toList s.toList)
  | _, _, .conv num_e fromBase toBase, x =>
      (runExpr num_e x).map (fun s => String.conv s fromBase toBase)
  | _, _, .urlEncode, x => some (String.urlEncode x)
  | _, _, .formatNumber v_e d_e, x => do
      let v ← runExpr v_e x
      let d ← runExpr d_e x
      pure (String.formatNumber v d)
  -- ── Date ──────────────────────────────────────────────────────────────
  | _, _, .year, d       => some d.year.toInt
  | _, _, .month, d      => some (d.month.toNat : Int)
  | _, _, .quarter, d    => some d.quarter.val
  | _, _, .dayOfYear, d  => some d.dayOfYear.val
  | _, _, .weekOfYear, d => some d.weekOfYear.val
  | _, _, .dayOfWeek, d  => some (PlainDate.sparkDayOfWeek d)
  | _, _, .weekDay, d    => some (PlainDate.sparkWeekday d)
  | _, _, .unixDate, d   => some d.toDaysSinceUNIXEpoch.toInt
  | _, _, .lastDay, d    => some (PlainDate.lastDay d)
  | _, _, .monthName, d  => some (PlainDate.monthName d)
  | _, _, .trunc fmt, d  => PlainDate.truncTo d fmt
  | _, _, .nextDay name, d => PlainDate.nextDay d name
  | _, _, .dateFormat pat, d => some (PlainDate.formatPattern d pat)
  | _, _, .dateAdd d_e n_e, x => do
      let d ← runExpr d_e x
      let n ← runExpr n_e x
      pure (PlainDate.addDaysInt d n)
  | _, _, .dateSub d_e n_e, x => do
      let d ← runExpr d_e x
      let n ← runExpr n_e x
      pure (PlainDate.subDaysInt d n)
  | _, _, .dateDiff e_e s_e, x => do
      let e ← runExpr e_e x
      let s ← runExpr s_e x
      pure (e.toDaysSinceUNIXEpoch.toInt - s.toDaysSinceUNIXEpoch.toInt)
  | _, _, .makeDate y_e m_e d_e, x => do
      let y  ← runExpr y_e x
      let m  ← runExpr m_e x
      let dd ← runExpr d_e x
      PlainDate.ofInts y m dd
  | _, _, .addMonths d_e n_e, x => do
      let d ← runExpr d_e x
      let n ← runExpr n_e x
      pure (PlainDate.addMonthsSpark d n)
  | _, _, .monthsBetween e_e s_e, x => do
      let e ← runExpr e_e x
      let s ← runExpr s_e x
      pure (PlainDate.monthsBetween e s)
  -- ── Array ─────────────────────────────────────────────────────────────
  | _, _, .size,           l => some l.length
  | _, _, .filter arr p,    input =>
      (runExpr arr input).map
        (fun l => l.filter (fun x => (runExpr p x).getD false))
  | _, _, .exists arr p,    input =>
      (runExpr arr input).map
        (fun l => l.any (fun x => (runExpr p x).getD false))
  | _, _, .forall arr p,    input =>
      (runExpr arr input).map
        (fun l => l.all (fun x => (runExpr p x).getD true))
  | _, _, .transform arr f, input =>
      (runExpr arr input).map
        (fun l => l.map (fun x => runExpr f x))
  | _, _, @Expr.arrayContains _ _ _ arr needle, input => do
      let l ← runExpr arr input
      let n ← runExpr needle input
      some (l.any (fun x => decide (x = n)))
  | _, _, .flatten,             l => some l.flatten
  | _, _, .reverse,            l => some l.reverse
  | _, _, .slice arr start lengthE, input => do
      let l   ← runExpr arr input
      let pos ← runExpr start input
      let len ← runExpr lengthE input
      some ((l.drop pos).take len)
  | _, _, .concatArray lhs rhs,     x => do
      let l ← runExpr lhs x
      let r ← runExpr rhs x
      pure (l ++ r)
  | _, _, @Expr.arrayDistinct _ _,  l => some l.eraseDups
  | _, _, .elementAt arr idx, input =>
      (runExpr arr input).bind (fun l =>
        (runExpr idx input).map (fun i =>
          if i ≥ 0 then l[i.toNat]?
          else l[(l.length - (-i).toNat)]?))
  | _, _, @Expr.arrayPosition _ _ _ arr needle, input => do
      let l ← runExpr arr input
      let n ← runExpr needle input
      some (l.idxOf? n)
  | _, _, .nilArr, _ => some []
  | _, _, .consArr e rest, x =>
      (runExpr rest x).map (fun r => runExpr e x :: r)
  | _, _, .arrayJoin arr_e sep nullRepl, x =>
      (runExpr arr_e x).map (fun l =>
        String.intercalate sep (l.filterMap (fun o =>
          match o with
          | some s => some s
          | none   => nullRepl)))
  | _, _, @Expr.arrayExcept _ _ inst a1 a2, x =>
      haveI := inst
      (runExpr a1 x).bind (fun l1 =>
        (runExpr a2 x).map (fun l2 =>
          (l1.filter (fun e => decide (e ∉ l2))).eraseDups))
  | _, _, .arrayRepeat e_e n_e, x => do
      let n ← runExpr n_e x
      pure (List.replicate n.toNat (runExpr e_e x))
  | _, _, .arrayInsert arr_e pos v_e, x => do
      let arr ← runExpr arr_e x
      pure (arrayInsertImpl arr pos (runExpr v_e x))
  | _, _, @Expr.arraysOverlap _ _ inst a1 a2, x =>
      haveI := inst
      (runExpr a1 x).bind (fun l1 =>
        (runExpr a2 x).bind (fun l2 =>
          if (l1.filterMap id).any (fun e => decide (e ∈ l2.filterMap id))
          then some true
          else if l1.any (·.isNone) ∨ l2.any (·.isNone) then none
          else some false))
  | _, _, .arrayCompact arr_e, x =>
      (runExpr arr_e x).map (fun l => l.filterMap id)
  | _, _, .sequence st_e sp_e stp_e, x => do
      let st  ← runExpr st_e x
      let sp  ← runExpr sp_e x
      let stp ← runExpr stp_e x
      pure ((seqImpl st sp stp).map some)
  -- ── Database aggregators ──────────────────────────────────────────────
  -- Database aggregators with null-skip semantics. The `filterMap id`
  -- pulls out the non-null column values; total aggregators
  -- (count/sum/product/distinctCount/all/any) wrap with `some` because
  -- they have a vacuous identity on empty; partial aggregators
  -- (avg/min/max) return `none` on empty/all-null input.
  | _, _, .countAll,       db => some db.length
  | _, _, @Expr.sum _ _ _ _ inst, db =>
      some (db.skipNullColumn inst.proof).sum
  | _, _, @Expr.sumDistinct _ _ _ _ _ inst, db =>
      some ((db.skipNullColumn inst.proof).dedup.sum)
  | _, _, @Expr.mode _ _ α _ inst, db =>
      -- argmax over distinct non-null values by occurrence count, with
      -- ties broken toward the smaller value (`deterministic=True`).
      match db.skipNullColumn inst.proof with
      | []       => none
      | x :: xs  =>
        let vals := x :: xs
        let count := fun (c : α) => vals.countP (fun y => decide (y = c))
        let pick := fun (best cand : α) =>
          if count cand > count best then cand
          else if count cand = count best then min best cand
          else best
        some (vals.dedup.foldl pick x)
  | _, _, @Expr.product _ _ _ _ inst, db =>
      some (db.skipNullColumn inst.proof).prod
  | _, _, @Expr.min _ _ _ _ inst, db =>
      List.fold1 (· ⊓ ·) (db.skipNullColumn inst.proof)
  | _, _, @Expr.max _ _ _ _ inst, db =>
      List.fold1 (· ⊔ ·) (db.skipNullColumn inst.proof)
  | _, _, @Expr.countDistinct _ _ _ _ inst, db =>
      some (db.skipNullColumn inst.proof).eraseDups.length
  | _, _, @Expr.avg _ _ α _ inst, db =>
      let vals := db.skipNullColumn inst.proof
      if vals.length = 0 then none
      else some (vals.sum / (vals.length : α))
  | _, _, @Expr.median _ _ α _ _ inst, db =>
      let vals := (db.skipNullColumn inst.proof).mergeSort (· ≤ ·)
      let n := vals.length
      if n = 0 then none
      else if n % 2 = 1 then vals[n / 2]?
      else do
        let a ← vals[n / 2 - 1]?
        let b ← vals[n / 2]?
        pure ((a + b) / 2)
  | _, _, @Expr.cutoff _ _ p inst, db =>
      let vals := db.skipNullColumn inst.proof
      let sorted := vals.mergeSort (· ≥ ·)
      sorted[(p * (vals.length : Rat)).floor.toNat]?
  | _, _, @Expr.pairwiseAgg _ _ _ _ _ _ _ instX instY f, db =>
      some ((db.map (fun row => do
        let x ← Row.getCol instX.proof row
        let y ← Row.getCol instY.proof row
        pure (f x y))).filterMap id).sum
  | _, _, @Expr.boolAnd _ _ inst, db =>
      some ((db.skipNullColumn inst.proof).all id)
  | _, _, @Expr.boolOr _ _ inst, db =>
      some ((db.skipNullColumn inst.proof).any id)
  | _, _, @Expr.bitAnd _ _ inst, db =>
      List.fold1 (· &&& ·) (db.skipNullColumn inst.proof)
  | _, _, @Expr.bitOr _ _ inst, db =>
      List.fold1 (· ||| ·) (db.skipNullColumn inst.proof)
  | _, _, @Expr.bitXor _ _ inst, db =>
      List.fold1 (· ^^^ ·) (db.skipNullColumn inst.proof)
  | _, _, @Expr.collectList _ _ _ inst, db =>
      some (db.skipNullColumn inst.proof)
  | _, _, @Expr.collectSet _ _ _ _ inst, db =>
      some (db.skipNullColumn inst.proof).eraseDups
  | _, _, @Expr.distinctLengthSum _ _ inst, db =>
      some ((db.skipNullColumn inst.proof).dedup.map String.length).sum
  | _, _, @Expr.listagg _ _ inst sep, db =>
      match db.skipNullColumn inst.proof with
      | []       => none
      | tokens   => some (String.listaggImpl sep tokens)
  | _, _, @Expr.count _ _ _ inst, db =>
      some (db.skipNullColumn inst.proof).length
  | _, _, @Expr.countIf _ _ inst, db =>
      some ((db.skipNullColumn inst.proof).countP id)
  | _, _, @Expr.histogramNumeric _ _ _ α _ inst, db =>
      let xs := db.skipNullColumn inst.proof
      some (if xs.length = 0 then [] else [((0 : α), xs.length)])
  | _, _, @Expr.maxByEnvelope _ _ _ α β _ _ instV instO, db =>
      let pairs : List (Option α × β) := db.filterMap (fun row =>
        match Row.getCol instO.proof row with
        | none   => none
        | some o => some (Row.getCol instV.proof row, o))
      match pairs with
      | []           => none
      | (_, o₀) :: _ =>
        let maxOrd : β := (pairs.map (·.2)).foldl max o₀
        let tieVals : List α :=
          pairs.filterMap (fun (v, o) => if o = maxOrd then v else none)
        some (maxOrd, tieVals)
  | _, _, @Expr.minByEnvelope _ _ _ α β _ _ instV instO, db =>
      let pairs : List (Option α × β) := db.filterMap (fun row =>
        match Row.getCol instO.proof row with
        | none   => none
        | some o => some (Row.getCol instV.proof row, o))
      match pairs with
      | []           => none
      | (_, o₀) :: _ =>
        let minOrd : β := (pairs.map (·.2)).foldl min o₀
        let tieVals : List α :=
          pairs.filterMap (fun (v, o) => if o = minOrd then v else none)
        some (minOrd, tieVals)
  | _, _, .collectAll,     db => some db
  -- ── Opaque UDF escape hatch ───────────────────────────────────────────
  | _, _, .udf _ f,        x => f x

/-! ### Expr-level semantic equivalence -/

-- Two Exprs that produce the same output on every input. Expr-level
-- counterpart of `DFOp.equiv` (`≈`) and `Pipeline.equiv` (`≋`).
def Expr.equiv {α β : Type} (expr exprRewritten : Expr α β) : Prop :=
  ∀ (input : α), runExpr expr input = runExpr exprRewritten input

infix:50 " ≃ " => Expr.equiv

/-! ## 5.6. Convenience: Expr.byName for typeclass-driven column access -/

/-- Build an `Expr.col` from a column name, letting Lean's typeclass search
synthesise the underlying `ColumnRef` proof via `FindCol`. Concrete schemas
resolve automatically; polymorphic contexts should use the explicit
`Expr.col h` form instead. -/
def Expr.byName {RowSchema : Schema} (name : ColName)
    {ColType : outParam Type}
    [finder : FindCol RowSchema name ColType] :
    Expr (Row RowSchema) ColType := Expr.col finder.proof

/-! ## 5.7. Convenience: Expr.byNames for multi-column projection -/

/-- `ProjectCols S names S'` is the list analogue of `FindCol`: it
synthesises the `consRow` chain projecting the columns of `S` listed in
`names` (in order; duplicates allowed) into a row of schema `S'`. The
`S'` is an `outParam`, computed by looking each name up in `S` via
`FindCol`. Its two instances mirror the list constructors of `names`. -/
class ProjectCols (RowSchema : Schema) (names : List ColName)
    (ProjSchema : outParam Schema) where
  projection : Expr (Row RowSchema) (Row ProjSchema)

instance ProjectCols.nilInst {RowSchema : Schema} :
    ProjectCols RowSchema [] [] where
  projection := .nilRow

instance ProjectCols.consInst {RowSchema : Schema} {name : ColName}
    {names : List ColName} {ColType : Type} {ProjSchema : Schema}
    [finder : FindCol RowSchema name ColType]
    [rest : ProjectCols RowSchema names ProjSchema] :
    ProjectCols RowSchema (name :: names)
      (⟨name, ColType⟩ :: ProjSchema) where
  projection := .consRow name (.col finder.proof) rest.projection

/-- Build a multi-column projection `Expr` from a list of column names —
the select-list analogue of `Expr.byName`. `Expr.byNames ["a", "b"]`
elaborates to `.consRow "a" (.col _) (.consRow "b" (.col _) .nilRow)`
with the projected schema computed by typeclass search, matching the
density of PySpark's `df.select("a", "b")`. Per `consRow` semantics the
outer Option is always `some`: a null cell flows into the projected
cell, never dropping the row. The name list must be a literal so the
instance search can peel it; polymorphic contexts should build the
`consRow` chain explicitly. -/
def Expr.byNames {RowSchema : Schema} (names : List ColName)
    {ProjSchema : Schema}
    [finder : ProjectCols RowSchema names ProjSchema] :
    Expr (Row RowSchema) (Row ProjSchema) := finder.projection

/-! ## 5.8. Convenience: column null tests -/

/-- Column-level `IS NOT NULL` (PySpark `F.col(name).isNotNull()`),
built from existing constructors: `compose (col …) (lit true)` yields
`some true` exactly on non-null cells (the monadic bind short-circuits
null), and `coalesce` turns the null case into `some false`. Total
(always returns `some _`). Canonical subset check for `DFOp.dropna`. -/
def Expr.colIsNotNull {RowSchema : Schema} (name : ColName)
    {ColType : Type} [finder : FindCol RowSchema name ColType] :
    Expr (Row RowSchema) Bool :=
  .coalesce (.compose (.col finder.proof) (.lit true)) (.lit false)

/-- Column-level `IS NULL` (PySpark `F.col(name).isNull()`); mirror of
`Expr.colIsNotNull`. -/
def Expr.colIsNull {RowSchema : Schema} (name : ColName)
    {ColType : Type} [finder : FindCol RowSchema name ColType] :
    Expr (Row RowSchema) Bool :=
  .coalesce (.compose (.col finder.proof) (.lit false)) (.lit true)

end LeanDBProof
