import Mathlib.Data.List.Dedup
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Bitwise
import LeanDBProof.Domain

namespace LeanDBProof

/-! ## 1. Schema and Row -/

abbrev ColName := String

-- A Column pairs a column name with its data type. The `type` field stores
-- the column's type (e.g. Nat, String, Bool) as a value of the `Type` universe.
structure Column where
  name : ColName
  type : Type

-- A Schema is a list of columns. For example:
--   [⟨"age", Nat⟩, ⟨"city", String⟩, ⟨"active", Bool⟩] : Schema
-- Named-field access (`c.name`, `c.type`) keeps code readable instead of
-- anonymous `.1` / `.2` projections.
abbrev Schema := List Column

-- `Row S` is the dependent tuple type for a single row whose columns match schema S.
-- The output `Type` here is a concrete **product type** built from the column types
-- in S; it lives in the same universe (Type 0) as Nat/String/Bool because product
-- types inhabit `Type (max u v)` and every column type we use is Type 0.
--
-- **Universal Option lift (D)**: every column value is wrapped in `Option`,
-- modelling Spark/SQL "every column is nullable unless declared NOT NULL".
-- A row `(some 30, none, ())` represents a record whose first column is 30
-- and whose second column is null.
--
-- Reducing Row by cases on the schema:
--   Row []                                  = Unit                e.g. ()
--   Row [⟨"age", Nat⟩]                       = Option Nat × Unit
--                                              e.g. (some 30, ())  or  (none, ())
--   Row [⟨"city", String⟩, ⟨"age", Nat⟩]     = Option String × Option Nat × Unit
--                                              e.g. (some "Seoul", some 30, ())
-- So Row turns a schema (a list of columns) into one concrete product type whose
-- elements are actual rows. Using Type rather than List Type is important:
-- List Type would be data (a list of types), but we need a type to inhabit with values.
-- The trailing Unit is a "terminator" that makes the recursive definition clean.
def Row : Schema → Type
  | []           => Unit
  | c :: rest    => Option c.type × Row rest

-- The two instances below prove that `DecidableEq` holds for `Row S` for any
-- schema S whose column types are all decidable. An instance in Lean is a
-- term that constructs the typeclass structure — i.e., a proof that the
-- type satisfies the class. These two together cover Row's two cases:
--   (1) base: `Row [] = Unit` is decidable (Unit has a builtin instance);
--   (2) step (conditional): if the head type T and the tail `Row rest` are
--       both decidable, then `Row ((n,T) :: rest) = T × Row rest` is too
--       (via the builtin product instance).
-- Typeclass search chains (2) down to (1), so any fully-decidable schema
-- automatically yields `DecidableEq (Row S)`. Needed by Database.groupBy
-- (which compares key rows via `=`) and by DFOp.distinct (which deduplicates).
instance : DecidableEq (Row []) := by
  show DecidableEq Unit
  infer_instance

instance {n : ColName} {T : Type} {rest : Schema}
    [DecidableEq T] [DecidableEq (Row rest)] :
    DecidableEq (Row (⟨n, T⟩ :: rest)) := by
  show DecidableEq (Option T × Row rest)
  infer_instance

-- Every `Row S` has a structural "all-null" inhabitant — every column
-- value is `none`. This matches Spark's ability to represent a
-- fully-null row, and is used as a fallback for partial expressions
-- in `runDFOp` (e.g. groupBy key extraction). Defined directly by
-- recursion (rather than as a typeclass instance) because the schema
-- `S` is universally quantified at use sites in `runDFOp`, where
-- typeclass synthesis can't recurse into an unknown `S`.
def Row.allNull : (S : Schema) → Row S
  | []         => ()
  | _ :: rest  => (none, Row.allNull rest)

-- Null out the cells of a row whose position is not marked `true` in
-- `keepFlags`; missing flags count as `false` (cell nulled). Schema is
-- unchanged. Implements the grouping-set projection of
-- rollup / cube / GROUPING SETS: kept cells carry the key value,
-- grouped-out cells become the NULL marker — which doubles as the
-- groupBy key, merging rows that agree on the kept cells.
def Row.keepCells : {S : Schema} → (keepFlags : List Bool) → Row S → Row S
  | [],     _,         _            => ()
  | _ :: _, keepFlags, (cell, tail) =>
      (if keepFlags.headD false then cell else none,
       Row.keepCells keepFlags.tail tail)

/-! ## 1.5. Schema uniqueness and named column lookup

  A schema's column names are required to be unique for named lookup to be
  unambiguous. Uniqueness is expressed as `Schema.NoDup` and enforced at
  call sites that need it (rather than baked into the `Schema` type).

  Named access goes through `ColumnRef S name α` — an inductive proof that
  column `name` exists in `S` with type `α`, carrying the position in its
  structure (head vs. repeated tail). Each proof corresponds to one concrete
  occurrence of the column; under `NoDup`, this occurrence is unique.
-/

-- Column names in S are distinct. Declared `abbrev` so decidability of
-- `List.Nodup` propagates through, letting `by decide` discharge NoDup
-- obligations for concrete schemas.
abbrev Schema.NoDup (S : Schema) : Prop :=
  (S.map Column.name).Nodup

-- `ColumnRef S name α` is a structural proof that `S` has a column called
-- `name` of type `α`.
--   `.head` — the first column of S is `⟨name, α⟩`.
--   `.tail h` — the head is a different column; the proof is deeper in the
--               tail.
-- Under `NoDup`, the constructor chosen is unique (no two distinct columns
-- share a name), so the proof term is canonical.
-- Signature reading: `Schema → ColName → Type → Type 1`.
--   - The third argument `Type` is the *column type* (Nat, String, …) — a
--     Type-0 value consumed as an index. Same kind of value that populates
--     a `Column`'s `type` field inside S.
--   - The output universe `Type 1` is the universe of **proof types**: a
--     proposition family indexed by Type-0 values must itself live in
--     Type 1 (because it takes Type 0 as a value). `ColumnRef S name α`
--     is inhabited by `head`/`tail` proof terms.
inductive ColumnRef : Schema → ColName → Type → Type 1 where
  | head {name α rest}     : ColumnRef (⟨name, α⟩ :: rest) name α
  | tail {name α rest c}   : ColumnRef rest name α → ColumnRef (c :: rest) name α

/-! ### Auto-synthesis of ColumnRef via typeclass

  `FindCol S name α` is a thin typeclass wrapper around `ColumnRef`. Its
  two instances mirror the inductive's two constructors and let Lean's
  typeclass search synthesise the proof automatically when the column
  name and (input or output) schema are concrete or inferable. The α is
  marked `outParam` so it is determined by the schema lookup rather than
  required as input.

  Concrete user code can then write `.byName "age"` (see `Expr.byName`
  later) instead of `.col (.tail (.tail .head))`. Polymorphic library
  code can either pass `[FindCol ..]` as a hypothesis or stick with an
  explicit `ColumnRef` proof.
-/

class FindCol (RowSchema : Schema) (name : ColName) (ColType : outParam Type)
    where
  proof : ColumnRef RowSchema name ColType

instance FindCol.headInst {name ColType rest} :
    FindCol (⟨name, ColType⟩ :: rest) name ColType where
  proof := .head

instance FindCol.tailInst {name ColType rest} {c : Column}
    [tailFinder : FindCol rest name ColType] :
    FindCol (c :: rest) name ColType where
  proof := .tail tailFinder.proof

/-! ## 2. Schema operation: ⊕ -/

def Schema.append (S₁ S₂ : Schema) : Schema := S₁ ++ S₂
infixl:65 " ⊕ " => Schema.append

def Row.append : (S₁ S₂ : Schema) → Row S₁ → Row S₂ → Row (S₁ ⊕ S₂)
  | [],        _, _,                  rightRow => rightRow
  | _ :: _,   S₂, (v, leftTail),      rightRow =>
      (v, Row.append _ S₂ leftTail rightRow)

/-- Schema-level splice: replace the type of the first column named `name`
with `β`, leaving all other columns untouched. The position of the column
is taken from the `ColumnRef` proof, so under `Schema.NoDup` the splice
hits the unique matching column. Used to type the output schema of
`DFOp.withColumnUpdate` (PySpark `df.withColumn` replace branch). -/
def Schema.replaceAt : {S : Schema} → {name : ColName} → {α : Type} →
    ColumnRef S name α → Type → Schema
  | ⟨n, _⟩ :: rest, _, _, .head,   β => ⟨n, β⟩ :: rest
  | c :: _,         _, _, .tail h, β => c :: Schema.replaceAt h β

/-- Row-level splice paired with `Schema.replaceAt`: replace the cell at
the position witnessed by `cr` with `newVal : Option β`, leaving all
other cells untouched. The output type is `Row (Schema.replaceAt cr β)`. -/
def Row.replaceCellAt : {S : Schema} → {name : ColName} → {α : Type} →
    (cr : ColumnRef S name α) → {β : Type} → Option β →
    Row S → Row (Schema.replaceAt cr β)
  | ⟨_, _⟩ :: _, _, _, .head,   _, newVal, (_, rest) => (newVal, rest)
  | _ :: _,      _, _, .tail h, _, newVal, (v, rest) =>
      (v, Row.replaceCellAt h newVal rest)

/-! ### Name-level schema edits (drop / rename / toDF)

  These back the schema-only DFOps. All are verified against PySpark
  4.1.1: `drop` and rename act on EVERY column with the matching name
  (no match → no-op, never an error), renames may create duplicate
  column names (Spark allows this; named `FindCol` access on such a
  schema loses its unique-target guarantee, exactly as Spark raises
  ambiguous-reference there), and `withColumnsRenamed` is the
  left-to-right sequential fold of single renames. Cell values and cell
  types are untouched throughout, so each Row companion is a
  shape-preserving recopy. -/

/-- Remove every column named `name` (PySpark `df.drop(name)`). -/
def Schema.dropAll (name : ColName) : Schema → Schema
  | []             => []
  | column :: rest =>
      if column.name = name then Schema.dropAll name rest
      else column :: Schema.dropAll name rest

/-- Row companion of `Schema.dropAll`: drop the cells of every column
named `name`, keeping the others verbatim. -/
def Row.dropAll (name : ColName) :
    {S : Schema} → Row S → Row (Schema.dropAll name S)
  | [], _ => ()
  | column :: _, (cell, tail) =>
      if h : column.name = name then by
        simpa [Schema.dropAll, h] using Row.dropAll name tail
      else by
        simpa [Schema.dropAll, h] using (cell, Row.dropAll name tail)

/-- Rename every column named `oldName` to `newName` (PySpark
`df.withColumnRenamed(old, new)`). Only the name component changes —
each column's `type` is preserved positionally, so the companion
`Row.renameAll` is definitionally cell-for-cell. -/
def Schema.renameAll (oldName newName : ColName) : Schema → Schema
  | []             => []
  | column :: rest =>
      ⟨if column.name = oldName then newName else column.name,
       column.type⟩ :: Schema.renameAll oldName newName rest

/-- Row companion of `Schema.renameAll`: the identity recopy (renaming
touches no cell). -/
def Row.renameAll (oldName newName : ColName) :
    {S : Schema} → Row S → Row (Schema.renameAll oldName newName S)
  | [], _ => ()
  | _ :: _, (cell, tail) => (cell, Row.renameAll oldName newName tail)

/-- Left-to-right sequential fold of single renames (PySpark
`df.withColumnsRenamed(map)` — verified to equal the chain of single
`withColumnRenamed` calls in entry order, so later entries see earlier
results; `{a→b, b→c}` ends with no `b` at all). -/
def Schema.renameAllFold (renames : List (ColName × ColName))
    (S : Schema) : Schema :=
  renames.foldl
    (fun current rename => Schema.renameAll rename.1 rename.2 current) S

/-- Row companion of `Schema.renameAllFold`. -/
def Row.renameAllFold :
    (renames : List (ColName × ColName)) → {S : Schema} → Row S →
    Row (Schema.renameAllFold renames S)
  | [],             _, row => row
  | rename :: rest, _, row =>
      Row.renameAllFold rest (Row.renameAll rename.1 rename.2 row)

/-- Replace all column names positionally (PySpark `df.toDF(*names)`).
Extra entries on either side are ignored here; `DFOp.toDF` carries an
arity proof so a length mismatch (a verified Spark error) is
unrepresentable at the op level. -/
def Schema.withNames : Schema → List ColName → Schema
  | [],             _                => []
  | _ :: _,         []               => []
  | column :: rest, newName :: names =>
      ⟨newName, column.type⟩ :: Schema.withNames rest names

/-- Row companion of `Schema.withNames`: identity recopy, truncating in
the (op-level unreachable) mismatch cases. -/
def Row.withNames :
    {S : Schema} → (names : List ColName) → Row S →
    Row (Schema.withNames S names)
  | [],     _,          _            => ()
  | _ :: _, [],         _            => ()
  | _ :: _, _ :: names, (cell, tail) => (cell, Row.withNames names tail)

/-- If `Suffix` has a column, then `Prefix ⊕ Suffix` also has it (the
column sits after `Prefix`). Used when the prefix schema is polymorphic
so typeclass search cannot recurse through it at elaboration time — we
construct the ColumnRef proof explicitly by induction on `Prefix`. -/
def ColumnRef.appendRight :
    {Suffix : Schema} → {name : ColName} → {ColType : Type} →
    (Prefix : Schema) → ColumnRef Suffix name ColType →
    ColumnRef (Prefix ⊕ Suffix) name ColType
  | _, _, _, [],         colRef => colRef
  | _, _, _, _ :: rest,  colRef =>
      .tail (ColumnRef.appendRight rest colRef)

/-- `FindCol` instance for `Prefix ⊕ Suffix`: when the schema is written
in append form and only `Suffix` is concrete enough for typeclass search,
delegate to `Suffix`'s `FindCol` and lift through `appendRight`. Lets
`Expr.byName` work in polymorphic-prefix contexts (e.g. recombine
functions taking `Database (KeySchema ⊕ ResultSchema)`). -/
instance FindCol.appendRightInst
    {name : ColName} {ColType : Type} {Prefix Suffix : Schema}
    [finder : FindCol Suffix name ColType] :
    FindCol (Prefix ⊕ Suffix) name ColType where
  proof := ColumnRef.appendRight Prefix finder.proof

-- Extract the named column's value from a row.
-- Under the universal Option lift, the returned value is `Option α`:
-- `none` if the column was null, `some a` if it had value `a`.
def Row.getCol : {S : Schema} → {name : ColName} → {α : Type} →
    ColumnRef S name α → Row S → Option α
  | _, _, _, .head,    (v, _)    => v
  | _, _, _, .tail h,  (_, tail) => Row.getCol h tail

-- Transform the named column in place (same-type). Under the Option
-- lift, the transform receives the wrapped `Option α` value, so the
-- caller controls null-handling (e.g. via `Option.map` for "leave
-- nulls untouched, transform Somes only").
def Row.transformAtCol : {S : Schema} → {name : ColName} → {α : Type} →
    ColumnRef S name α → (Option α → Option α) → Row S → Row S
  | _, _, _, .head,   f, (v, tail) => (f v, tail)
  | _, _, _, .tail h, f, (v, tail) => (v, Row.transformAtCol h f tail)

/-! ## 3. Database and GroupedDatabase -/

-- A Database for schema S is just a list of rows of that schema:
--   Database S = List (Row S)
-- Each element is one row tuple, so a Database value is a SQL-like table
-- whose rows match S.
-- Universe-wise: Row S : Type 0 (it is a product of Type-0 column types), and
-- List preserves the universe (List : Type u → Type u), so Database S : Type 0
-- = Type. This is *not* List Type (which would be Type 1, a list of types as
-- metadata) — it is a list of values of the type Row S.
abbrev Database (S : Schema) : Type := List (Row S)

-- Skip-null projection of a single column to a `List α`: drops every row
-- where the column cell is `none` (matches Spark SQL aggregator semantics
-- which ignore null cells). Used uniformly by every `*Over` aggregator's
-- `runExpr` case and by the row-level lemmas in `Lemma/Decomp.lean`, so both
-- sides reduce to the same surface form when proofs unfold.
def Database.skipNullColumn {S : Schema} {name : ColName} {α : Type}
    (db : Database S) (proof : ColumnRef S name α) : List α :=
  (db.map (Row.getCol proof)).filterMap id

-- Optional foldl-from-head: `none` on empty input, else
-- `some (xs.tail.foldl op xs.head)`. Used by bitwise aggregators
-- (BIT_AND / BIT_OR / BIT_XOR) which lack a Nat identity element on
-- the AND side and follow Spark's null-on-empty convention.
def List.fold1 {α : Type} (op : α → α → α) : List α → Option α
  | []      => none
  | x :: xs => some (xs.foldl op x)

-- Listagg implementation joining strings with a separator. User-side
-- analog of `String.intercalate` whose `.go` accumulator is `private`
-- in core Lean and so can't be unfolded for length-arithmetic proofs.
-- `listaggImpl sep [x, y, z] = x ++ sep ++ y ++ sep ++ z`.
def String.listaggImpl (sep : String) : List String → String
  | []        => ""
  | [x]       => x
  | x :: xs   => x ++ sep ++ String.listaggImpl sep xs

-- `KeyDBPair KeySchema RowSchema` bundles a group's key row with the
-- sub-database (the rows belonging to that key, packaged as a Database).
-- Named fields keep downstream code readable (`.key`, `.subDB`) instead
-- of anonymous `.1` / `.2` pair projections.
structure KeyDBPair (KeySchema RowSchema : Schema) where
  key   : Row KeySchema
  subDB : Database RowSchema

-- A GroupedDatabase is the result of partitioning a Database RowSchema by
-- a key in KeySchema: a list of `KeyDBPair` entries (one per distinct
-- key). Lives in Type 0 just like Database, since Row KeySchema and
-- List (Row RowSchema) are both Type 0.
abbrev GroupedDatabase (KeySchema RowSchema : Schema) : Type :=
  List (KeyDBPair KeySchema RowSchema)

/-! ## 4. DataKind: the mode of a collection (flat or grouped) -/

-- `DataKind` is a **tag type** — a type whose values serve as compile-time
-- tags distinguishing flat tables from grouped collections. Its values
-- (constructed by `.flat S` or `.grouped K S`) are the individual **tag
-- values**. This split mirrors Spark's `DataFrame` vs
-- `RelationalGroupedDataset` at the type level, so operators (see DFOp
-- below) can enforce which mode they apply to.
-- Universe: DataKind : Type 1 because its constructors take Schema
-- arguments, and Schema : Type 1 (a Schema carries `Type`-valued column
-- types).
inductive DataKind : Type 1 where
  | flat    (RowSchema : Schema)              : DataKind
  | grouped (KeySchema RowSchema : Schema)    : DataKind

-- `toType` maps each DataKind tag value to its actual runtime data type:
--   .flat RowSchema       ↦ Database RowSchema
--                           : Type   (≡ List (Row RowSchema))
--   .grouped KeySchema RowSchema
--                         ↦ GroupedDatabase KeySchema RowSchema : Type
--                           (≡ List (Row KeySchema × List (Row RowSchema)))
-- Both `Database` and `GroupedDatabase` live in Type 0 (= Type), so this
-- is `DataKind → Type` (not `DataKind → Type 1`). The tag type `DataKind`
-- itself is Type 1, but the *data* each tag value points to is ordinary
-- Type 0.
abbrev DataKind.toType : DataKind → Type
  | .flat RowSchema                  => Database RowSchema
  | .grouped KeySchema RowSchema     => GroupedDatabase KeySchema RowSchema

/-- Output cardinality of a database, uniform across both data kinds.
    Both `Database` and `GroupedDatabase` are `List`s at runtime, so
    row count is `List.length` in either case. Used by the `Card`
    metaproperty to state operator-parameterized cardinality relations
    independent of the flat / grouped distinction. -/
def DataKind.size : (kind : DataKind) → kind.toType → Nat
  | .flat _,      db  => db.length
  | .grouped _ _, gdb => gdb.length

/-! ## 5. GroupBy -/

-- groupBy: collect distinct keys appearing in `db`, then for each distinct
-- key emit a group containing all rows of `db` with that key (in their
-- original db-order). Group order follows `(db.map key).dedup` (Mathlib
-- semantics — last-occurrence). Rows within each group preserve db's order
-- via `List.filter`.
def Database.groupBy {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema) :
    GroupedDatabase KeySchema RowSchema :=
  (db.map key).dedup.map fun k => ⟨k, db.filter fun r => key r = k⟩

end LeanDBProof
