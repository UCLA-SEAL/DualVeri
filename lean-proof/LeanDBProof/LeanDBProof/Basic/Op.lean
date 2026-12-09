import LeanDBProof.Basic.Expr

namespace LeanDBProof

/-! ## 6. Operator types -/

/-- A single sort key for `DFOp.sortBy`. Stores a row-comparator
    `cmp : Row → Row → Ordering` directly (already encoding direction),
    so the multi-key sort can be expressed as a list of `SortKey`
    applied lexicographically.

    Build via `SortKey.byExpr keyExpr ascending`. -/
structure SortKey (RowSchema : Schema) : Type 1 where
  cmp : Row RowSchema → Row RowSchema → Ordering

/-- Build a `SortKey` from a column-extracting `Expr` and a direction.
    `ascending = true` orders by `Ord.compare`; `false` swaps the
    ordering (descending). -/
noncomputable def SortKey.byExpr {RowSchema : Schema} {KeyType : Type} [Ord KeyType]
    (keyExpr : Expr (Row RowSchema) KeyType) (ascending : Bool) :
    SortKey RowSchema :=
  { cmp := fun r1 r2 =>
      let result := Ord.compare (runExpr keyExpr r1) (runExpr keyExpr r2)
      if ascending then result else result.swap }

/-- Lexicographic comparator built from a list of `SortKey`s. The first
    key whose comparator returns non-`eq` decides the order; if all keys
    return `eq`, the result is `eq`. -/
def SortKey.lexCompare {RowSchema : Schema}
    (keys : List (SortKey RowSchema))
    (r1 r2 : Row RowSchema) : Ordering :=
  match keys with
  | []         => Ordering.eq
  | k :: rest  =>
    match k.cmp r1 r2 with
    | Ordering.eq => SortKey.lexCompare rest r1 r2
    | other       => other

-- Column-name rendering for pivot values, matching PySpark's verified
-- (4.1.1) output-column naming letter-for-letter: a String value names
-- its column as-is; Int/Nat render in decimal; Bool renders lowercase
-- ("true"/"false"); the null pivot value names its column "null".
-- Only types whose rendering is verified exact get an instance —
-- fractional values (Spark doubles) are deliberately excluded: Java's
-- shortest-round-trip double rendering has no verified Lean
-- counterpart, so a fractional pivot does not typecheck at all rather
-- than diverging.
class PivotColName (V : Type) where
  render : Option V → ColName

instance : PivotColName String where
  render
    | some s => s
    | none   => "null"

instance : PivotColName Int where
  render
    | some i => toString i
    | none   => "null"

instance : PivotColName Nat where
  render
    | some n => toString n
    | none   => "null"

instance : PivotColName Bool where
  render
    | some true  => "true"
    | some false => "false"
    | none       => "null"

-- DFOp transforms between data kinds (flat ↔ grouped). Each predicate /
-- transform / key / aggregator is hosted as an `Expr`, matching paper's
-- "operator hosting a column expression" model.
--
-- Each constructor names a PySpark DataFrame method (1-to-1):
--   filter            ↔ df.filter / df.where
--   dropna            ↔ df.dropna(how, thresh, subset) / df.na.drop()
--   select            ↔ df.select(*cols)
--   fillna            ↔ df.fillna(value) / df.na.fill — one column per
--                       op; the dict form is a pipeline of these
--   replace           ↔ df.replace(to_replace, value) / df.na.replace —
--                       same one-column-per-op shape
--   withColumnUpdate  ↘ df.withColumn(name, col) — replace branch
--   withColumnAdd     ↗ df.withColumn(name, col) — add branch
--   distinct          ↔ df.distinct
--   dropDuplicates    ↔ df.dropDuplicates(subset=...)
--   groupBy           ↔ df.groupBy
--   agg               ↔ GroupedData.agg  (grouped input)
--   aggAll            ↔ df.agg(...) ≡ df.groupBy().agg(...) (whole-DataFrame
--                       aggregation, no grouping keys)
--   groupingSets      ↔ df.groupingSets(sets, *cols).agg(...)
--   rollup            ↔ df.rollup(*cols).agg(...)
--   cube              ↔ df.cube(*cols).agg(...)
--   pivot             ↔ df.groupBy(*keys).pivot(col, values).agg(f)
--                       (explicit values list, single aggregator)
--   orderBy           ↔ df.orderBy / df.sort
--   limit             ↔ df.limit
--   offset            ↔ df.offset
--   drop              ↔ df.drop(name) — one name per op; df.drop(*cols)
--                       is a pipeline of these
--   withColumnRenamed ↔ df.withColumnRenamed(old, new)
--   withColumnsRenamed↔ df.withColumnsRenamed(map)
--   toDF              ↔ df.toDF(*names)
--   summary           ↔ df.summary / df.describe (precomputed-row stub —
--                       PySpark would compute count/mean/min/max/…; here
--                       the user supplies the result rows)
--   melt              ↔ df.melt / df.unpivot
--   stack             ↔ df.selectExpr(ids…, "stack(n, e₁…e_k) as (…)")
--   explode           ↔ df.select(ids, F.explode(col))
--   explodeOuter      ↔ df.select(ids, F.explode_outer(col))
--   posexplode        ↔ df.select(ids, F.posexplode(col))
--   posexplodeOuter   ↔ df.select(ids, F.posexplode_outer(col))
--   inline            ↔ df.select(ids, F.inline(col))
--   inlineOuter       ↔ df.select(ids, F.inline_outer(col))
--
-- The explode family are not DataFrame methods in PySpark but
-- `pyspark.sql.functions` row generators used inside a `select`; the
-- `select`'s id columns are folded into the constructor as `extractId`,
-- mirroring `melt`'s shape.
inductive DFOp : DataKind → DataKind → Type 1 where
  | filter    {RowSchema : Schema} (expr : Expr (Row RowSchema) Bool)
      : DFOp (.flat RowSchema) (.flat RowSchema)
  -- Row-level null filter (PySpark `df.dropna(how, thresh, subset)`,
  -- alias `df.na.drop()`). Verified semantics (4.1.1): keep a row iff
  -- the number of checked columns holding a non-null value is ≥
  -- `threshold`. The PySpark parameters map onto it as
  --   how='any'  ↔ threshold = subsetChecks.length
  --   how='all'  ↔ threshold = 1
  --   thresh=k   ↔ threshold = k
  -- The subset is hosted as one Bool Expr per checked column —
  -- canonically `Expr.colIsNotNull name`. The threshold couples the
  -- columns inside a single op, so unlike fillna/replace this is NOT
  -- expressible as a per-column pipeline.
  | dropna {RowSchema : Schema}
      (subsetChecks : List (Expr (Row RowSchema) Bool))
      (threshold : Nat)
      : DFOp (.flat RowSchema) (.flat RowSchema)
  -- General row→row column projection (PySpark `df.select(*cols)`).
  -- The Expr is typically built with `Expr.consRow`/`Expr.nilRow` to
  -- emit the new row, but any Row→Row Expr is accepted.
  | select    {RowSchema RowSchema' : Schema}
      (expr : Expr (Row RowSchema) (Row RowSchema'))
      : DFOp (.flat RowSchema) (.flat RowSchema')
  -- Replace branch of PySpark `df.withColumn(name, col)`. Schema splice:
  -- the column's *type* is replaced with `β` (column count unchanged),
  -- so type-changing replacements (e.g. `F.lit("hello")` over an int
  -- column) are supported. `e` reads the whole row, matching PySpark's
  -- `col` semantics where the Column expression may reference any
  -- columns.
  | withColumnUpdate
      {RowSchema : Schema} (name : ColName)
      {α β : Type} [finder : FindCol RowSchema name α]
      (e : Expr (Row RowSchema) β) :
      DFOp (.flat RowSchema)
           (.flat (Schema.replaceAt finder.proof β))
  -- Add branch of PySpark `df.withColumn(name, col)`. New column is
  -- appended at the schema tail with type `β`. Caller is responsible
  -- for ensuring `name` does not already occur in `RowSchema`
  -- (otherwise the resulting schema violates `Schema.NoDup`).
  | withColumnAdd
      {RowSchema : Schema} (name : ColName) {β : Type}
      (e : Expr (Row RowSchema) β) :
      DFOp (.flat RowSchema)
           (.flat (RowSchema ⊕ [⟨name, β⟩]))
  -- Null fill for one column (PySpark `df.fillna(value)` /
  -- `df.na.fill`). Verified (4.1.1): PySpark fills only the columns
  -- whose type matches the value — hence the one-column-per-op shape;
  -- the dict form `fillna({'b': …, 'c': …})` is a pipeline of these,
  -- and the scalar form expands to the type-matching columns at host
  -- level. Schema unchanged; null cells of `name` become `fillValue`,
  -- non-null cells are untouched.
  | fillna {RowSchema : Schema} (name : ColName) {α : Type}
      [finder : FindCol RowSchema name α] (fillValue : α)
      : DFOp (.flat RowSchema) (.flat RowSchema)
  -- Value replacement in one column (PySpark
  -- `df.replace(to_replace, value)` / `df.na.replace`). Verified
  -- (4.1.1): only cells equal to `toReplace` change; null cells stay
  -- null. Same one-column-per-op shape as `fillna` (PySpark applies
  -- the replacement to every type-matching column; that expansion is
  -- a pipeline of these).
  | replace {RowSchema : Schema} (name : ColName) {α : Type}
      [DecidableEq α] [finder : FindCol RowSchema name α]
      (toReplace newValue : α)
      : DFOp (.flat RowSchema) (.flat RowSchema)
  | distinct  {RowSchema : Schema} [DecidableEq (Row RowSchema)]
      : DFOp (.flat RowSchema) (.flat RowSchema)
  | groupBy   {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
      (key : Expr (Row RowSchema) (Row KeySchema))
      : DFOp (.flat RowSchema) (.grouped KeySchema RowSchema)
  -- Covers `GroupedData.agg` (Spark groupBy(...).agg(...)). The
  -- whole-DataFrame form `df.agg(...)` is `aggAll` below — a flat → flat
  -- aggregator, distinct from this grouped → flat shape.
  | agg       {KeySchema RowSchema AggSchema : Schema}
      (aggregator : Expr (Database RowSchema) (Row AggSchema))
      : DFOp (.grouped KeySchema RowSchema) (.flat (KeySchema ⊕ AggSchema))
  -- Whole-DataFrame aggregation: PySpark `df.agg(...)`, which Spark
  -- defines as (and we verified to behave identically to)
  -- `df.groupBy().agg(...)`. Unlike keyed groupBy+agg — which yields
  -- zero rows on an empty input — the global form always emits exactly
  -- one output row; on an empty database PySpark returns a single row
  -- of null cells (count() being 0, sums/mins being null). Accordingly
  -- an aggregator returning `none` falls back to the all-null row.
  | aggAll    {RowSchema AggSchema : Schema}
      (aggregator : Expr (Database RowSchema) (Row AggSchema))
      : DFOp (.flat RowSchema) (.flat AggSchema)
  -- Multi-grouping-set aggregation: PySpark
  -- `df.groupingSets(sets, *cols).agg(...)` — the general form of
  -- rollup / cube, exposed directly as a DataFrame method in Spark 4.x.
  -- One Bool keep-mask per grouping set, over the key row's positions:
  -- `true` = column is in the set (cell kept as group key), `false` or
  -- missing = grouped out (cell becomes the NULL marker). The output
  -- is the per-mask groupBy+agg tables concatenated; the aggregator is
  -- applied to the ORIGINAL rows of each group (verified on 4.1.1 via
  -- avg: subtotal = avg over all rows, not avg of sub-averages).
  -- Further verified: empty input → zero rows (no grand-total row,
  -- unlike `aggAll`); duplicate sets duplicate their rows; data-null
  -- keys are indistinguishable from NULL markers in the output. Like
  -- `agg`, this fuses Spark's GroupedData step with its `.agg(...)`.
  | groupingSets {RowSchema KeySchema AggSchema : Schema}
      [DecidableEq (Row KeySchema)]
      (key : Expr (Row RowSchema) (Row KeySchema))
      (aggregator : Expr (Database RowSchema) (Row AggSchema))
      (masks : List (List Bool))
      : DFOp (.flat RowSchema) (.flat (KeySchema ⊕ AggSchema))
  -- PySpark `df.rollup(*cols).agg(...)`: groupingSets over the n+1 key
  -- prefixes — hierarchical subtotals plus grand total.
  | rollup {RowSchema KeySchema AggSchema : Schema}
      [DecidableEq (Row KeySchema)]
      (key : Expr (Row RowSchema) (Row KeySchema))
      (aggregator : Expr (Database RowSchema) (Row AggSchema))
      : DFOp (.flat RowSchema) (.flat (KeySchema ⊕ AggSchema))
  -- PySpark `df.cube(*cols).agg(...)`: groupingSets over all 2^n key
  -- subsets.
  | cube {RowSchema KeySchema AggSchema : Schema}
      [DecidableEq (Row KeySchema)]
      (key : Expr (Row RowSchema) (Row KeySchema))
      (aggregator : Expr (Database RowSchema) (Row AggSchema))
      : DFOp (.flat RowSchema) (.flat (KeySchema ⊕ AggSchema))
  -- PySpark `df.groupBy(*keys).pivot(col, values).agg(f)` — explicit
  -- `values` list, single aggregator. Verified semantics (4.1.1):
  -- * one output row per key group; one output column per entry of
  --   `values`, in list order, named by `PivotColName.render` (which
  --   matches Spark's rendering letter-for-letter on the instance
  --   types) and typed by the aggregator's result;
  -- * cell (group, v) = aggregator over the group's rows whose pivot
  --   value equals v; if NO row matches, the cell is NULL directly —
  --   verified with `count`, whose empty-match cell shows null, not 0,
  --   so the cell is not `f(∅)`;
  -- * a `none` entry is legal: its column (named "null") collects the
  --   rows whose pivot value is null; values absent from the data give
  --   an all-null column; empty input gives zero rows.
  -- The values-omitted PySpark form (columns derived from the data's
  -- distinct values) is NOT modeled: its output schema is
  -- data-dependent, which a typed model cannot express. Multi-agg
  -- pivot (Spark's "value_alias" column naming) is also out until its
  -- naming corners are probed.
  | pivot {RowSchema KeySchema : Schema} {V AggValue : Type}
      [DecidableEq (Row KeySchema)] [DecidableEq V] [PivotColName V]
      (key : Expr (Row RowSchema) (Row KeySchema))
      (pivotValue : Expr (Row RowSchema) V)
      (values : List (Option V))
      (aggregator : Expr (Database RowSchema) AggValue)
      : DFOp (.flat RowSchema)
             (.flat (KeySchema ⊕ values.map
                (fun v => (⟨PivotColName.render v, AggValue⟩ : Column))))
  | orderBy   {RowSchema : Schema} (keys : List (SortKey RowSchema))
      : DFOp (.flat RowSchema) (.flat RowSchema)
  | limit     {RowSchema : Schema} (n : Nat)
      : DFOp (.flat RowSchema) (.flat RowSchema)
  -- Skip the first `n` rows; dual of `limit`. Matches PySpark `offset`.
  | offset    {RowSchema : Schema} (n : Nat)
      : DFOp (.flat RowSchema) (.flat RowSchema)
  -- Keep one representative row per distinct key (first occurrence in the
  -- input order). Models PySpark `dropDuplicates(subset=[...])`.
  | dropDuplicates {RowSchema KeySchema : Schema}
      [DecidableEq (Row KeySchema)]
      (key : Expr (Row RowSchema) (Row KeySchema))
      : DFOp (.flat RowSchema) (.flat RowSchema)
  -- Replace the input database with a fixed constant database. Input is
  -- fully polymorphic since it is ignored. Models PySpark `summary` /
  -- `describe`, whose output is determined by metadata, not row content
  -- — the actual statistic computation is left to the caller, which
  -- supplies the resulting `rows`.
  | summary {InputSchema OutputSchema : Schema}
      (rows : Database OutputSchema)
      : DFOp (.flat InputSchema) (.flat OutputSchema)
  -- Schema-only ops (verified 4.1.1; see `Schema.dropAll` & friends in
  -- Data.lean for the corner semantics). Cell values never change.
  -- PySpark `df.drop(name)`: remove EVERY column with that name; no
  -- match → no-op. The multi-name form `df.drop(*cols)` is a pipeline
  -- of these.
  | drop {RowSchema : Schema} (name : ColName)
      : DFOp (.flat RowSchema) (.flat (Schema.dropAll name RowSchema))
  -- PySpark `df.withColumnRenamed(old, new)`: rename EVERY column
  -- named `old`; no match → no-op; may create duplicate names (Spark
  -- allows this — named access on the result then loses its
  -- unique-target guarantee, as Spark raises ambiguous-reference).
  | withColumnRenamed {RowSchema : Schema} (oldName newName : ColName)
      : DFOp (.flat RowSchema)
             (.flat (Schema.renameAll oldName newName RowSchema))
  -- PySpark `df.withColumnsRenamed(map)`: verified to be the
  -- left-to-right sequential fold of single renames — entry order
  -- matters ({a→b, b→c} renames the original b too).
  | withColumnsRenamed {RowSchema : Schema}
      (renames : List (ColName × ColName))
      : DFOp (.flat RowSchema)
             (.flat (Schema.renameAllFold renames RowSchema))
  -- PySpark `df.toDF(*names)`: positional rename of all columns. The
  -- arity proof makes Spark's verified length-mismatch error an
  -- unconstructible op.
  | toDF {RowSchema : Schema} (names : List ColName)
      (arity : names.length = RowSchema.length)
      : DFOp (.flat RowSchema) (.flat (Schema.withNames RowSchema names))
  -- Wide → long reshape (PySpark `df.melt`). Each input row becomes
  -- `valueCols.length` output rows, one per value column. Each output row
  -- carries the projected id portion plus two extra columns: a `String`
  -- label (the value-column's name) and the value itself.
  --
  -- Design notes:
  -- * `valueType` is a single Type — all value columns must share it
  --   (PySpark's runtime unification, made compile-time here).
  -- * `extractId` is an `Expr` projecting the id portion of each row,
  --   matching `select`'s style; `idSchema` is named explicitly since
  --   the result type alone does not determine it.
  -- * `valueCols : List (ColName × Expr ...)` pairs each output label with
  --   the per-row value extractor; the label appears under
  --   `variableName` in the output.
  | melt {RowSchema idSchema : Schema} {valueType : Type}
      (extractId : Expr (Row RowSchema) (Row idSchema))
      (valueCols : List (ColName × Expr (Row RowSchema) valueType))
      (variableName valueName : ColName)
      : DFOp (.flat RowSchema)
             (.flat (idSchema ⊕
                       [⟨variableName, String⟩, ⟨valueName, valueType⟩]))
  -- SQL `stack(n, e₁, …, e_k)` — a selectExpr-only row generator.
  -- Verified (4.1.1): each input row yields EXACTLY n output rows; the
  -- args, evaluated against that input row, are cut into groups of
  -- ⌈k/n⌉ (one group per output row), and a short final group is
  -- padded with NULL.
  --
  -- The cut is static — fixed by the call site, independent of data —
  -- so it happens when constructing `rowExprs`: each group becomes one
  -- row-building Expr over the SAME input row (groups are independent;
  -- no cross-group references exist in stack), and the NULL padding is
  -- `Expr.null` cells. Per-position type agreement, which Spark's
  -- analyzer checks at runtime, is enforced at compile time by the
  -- shared `OutSchema`. `extractId` carries the other select-list
  -- columns (copied onto each generated row), as in melt / explode.
  | stack {RowSchema idSchema OutSchema : Schema}
      (extractId : Expr (Row RowSchema) (Row idSchema))
      (rowExprs : List (Expr (Row RowSchema) (Row OutSchema)))
      : DFOp (.flat RowSchema) (.flat (idSchema ⊕ OutSchema))
  -- Long ← array reshape (PySpark `F.explode` inside a `select`). Each
  -- input row becomes one output row per array element. Semantics
  -- verified on PySpark 4.1.1:
  -- * a row whose array is null OR empty produces no output rows;
  -- * a null *element* inside the array is kept, yielding a row with a
  --   null cell — hence the element stream is `List (Option elemType)`,
  --   matching `Expr.transform`'s element-nullability convention. A
  --   plain non-null array lifts via `Expr.transform arr Expr.id`.
  -- Rows whose `extractId` yields `none` are dropped (melt precedent).
  | explode {RowSchema idSchema : Schema} {elemType : Type}
      (extractId : Expr (Row RowSchema) (Row idSchema))
      (extractArray : Expr (Row RowSchema) (List (Option elemType)))
      (colName : ColName)
      : DFOp (.flat RowSchema) (.flat (idSchema ⊕ [⟨colName, elemType⟩]))
  -- Outer variant (PySpark `F.explode_outer`): a null-or-empty array
  -- produces ONE output row with a null element cell (verified),
  -- indistinguishable from a kept null element — exactly as in PySpark.
  | explodeOuter {RowSchema idSchema : Schema} {elemType : Type}
      (extractId : Expr (Row RowSchema) (Row idSchema))
      (extractArray : Expr (Row RowSchema) (List (Option elemType)))
      (colName : ColName)
      : DFOp (.flat RowSchema) (.flat (idSchema ⊕ [⟨colName, elemType⟩]))
  -- `F.posexplode`: like `explode` plus a 0-based position column
  -- (verified: null elements still occupy a position).
  | posexplode {RowSchema idSchema : Schema} {elemType : Type}
      (extractId : Expr (Row RowSchema) (Row idSchema))
      (extractArray : Expr (Row RowSchema) (List (Option elemType)))
      (posName colName : ColName)
      : DFOp (.flat RowSchema)
             (.flat (idSchema ⊕ [⟨posName, Nat⟩, ⟨colName, elemType⟩]))
  -- `F.posexplode_outer`: null-or-empty array → one row with null pos
  -- AND null element cells (verified).
  | posexplodeOuter {RowSchema idSchema : Schema} {elemType : Type}
      (extractId : Expr (Row RowSchema) (Row idSchema))
      (extractArray : Expr (Row RowSchema) (List (Option elemType)))
      (posName colName : ColName)
      : DFOp (.flat RowSchema)
             (.flat (idSchema ⊕ [⟨posName, Nat⟩, ⟨colName, elemType⟩]))
  -- `F.inline`: explode an array of structs, splicing each struct's
  -- columns into the output schema (no single element column). Verified:
  -- null/empty array drops the row; a null struct *element* yields a row
  -- whose spliced cells are all null — modeled by `Option (Row ...)`
  -- elements degrading to the all-null row.
  | inline {RowSchema idSchema StructSchema : Schema}
      (extractId : Expr (Row RowSchema) (Row idSchema))
      (extractArray :
        Expr (Row RowSchema) (List (Option (Row StructSchema))))
      : DFOp (.flat RowSchema) (.flat (idSchema ⊕ StructSchema))
  -- `F.inline_outer`: null-or-empty array → one row with all struct
  -- cells null (verified).
  | inlineOuter {RowSchema idSchema StructSchema : Schema}
      (extractId : Expr (Row RowSchema) (Row idSchema))
      (extractArray :
        Expr (Row RowSchema) (List (Option (Row StructSchema))))
      : DFOp (.flat RowSchema) (.flat (idSchema ⊕ StructSchema))

-- `Action S V` is a **scalar reduction** on a flat Database S: it consumes the
-- whole database and produces a single value of type V. Only the genuine
-- DataFrame-action constructors live here; Spark-Column-style aggregators
-- (size, exists, forall, contains) live in `Expr` instead.
--
-- Each constructor names a PySpark DataFrame action (verified on 4.1.1):
--   count           ↔ df.count()
--   collect         ↔ df.collect()
--   reduce          ↔ df.rdd fold-style reduction (host-level)
--   first           ↔ df.first()
--   take            ↔ df.take(n)
--   tail            ↔ df.tail(n)
--   isEmpty         ↔ df.isEmpty()
--   head            ↔ df.head(n)   — alias of take (identical runAction)
--   head?           ↔ df.head()    — alias of first (identical runAction)
--   toLocalIterator ↔ df.toLocalIterator() — alias of collect; iterator
--                     laziness is operational only, invisible here
inductive Action : Schema → Type → Type 1 where
  | count   {RowSchema : Schema} : Action RowSchema Nat
  | collect {RowSchema : Schema} : Action RowSchema (Database RowSchema)
  | reduce  {RowSchema : Schema} {V : Type}
      (z : V) (f : Row RowSchema → V → V) : Action RowSchema V
  | first   {RowSchema : Schema} :
      Action RowSchema (Option (Row RowSchema))
  | take    {RowSchema : Schema} (n : Nat) :
      Action RowSchema (Database RowSchema)
  -- Last `n` rows in input order (PySpark `df.tail(n)`); dual of `take`.
  | tail    {RowSchema : Schema} (n : Nat) :
      Action RowSchema (Database RowSchema)
  | isEmpty {RowSchema : Schema} : Action RowSchema Bool
  -- PySpark `df.head(n)`: first `n` rows, `[]` on empty input. Verified
  -- alias of `take` — kept as its own constructor so the PySpark name
  -- is part of the inductive.
  | head    {RowSchema : Schema} (n : Nat) :
      Action RowSchema (Database RowSchema)
  -- PySpark `df.head()` (no-argument form): first row, `None` on empty
  -- input (hence `Option`). Verified alias of `first`.
  | head?   {RowSchema : Schema} :
      Action RowSchema (Option (Row RowSchema))
  -- PySpark `df.toLocalIterator()`: order-preserving traversal of all
  -- rows. Verified alias of `collect`.
  | toLocalIterator {RowSchema : Schema} :
      Action RowSchema (Database RowSchema)

/-! ## 7. Operator execution -/

-- Keep-masks for `rollup` over an n-column key: the n+1 prefixes,
-- longest first — [true×n], [true×(n-1)], …, []. Missing flags read as
-- `false` in `Row.keepCells`, so `List.replicate j true` suffices.
def rollupKeepMasks (keyWidth : Nat) : List (List Bool) :=
  (List.range (keyWidth + 1)).reverse.map
    (fun keptCount => List.replicate keptCount true)

-- Keep-masks for `cube` over an n-column key: all 2^n flag vectors.
def cubeKeepMasks : Nat → List (List Bool)
  | 0            => [[]]
  | keyWidth + 1 =>
      (cubeKeepMasks keyWidth).flatMap
        (fun mask => [true :: mask, false :: mask])

-- Shared execution core of `groupingSets` / `rollup` / `cube`. One
-- grouping-set table per mask: group the ORIGINAL database by the
-- masked key (kept cells = key value, grouped-out cells = NULL
-- marker — the mask merges rows agreeing on the kept cells), apply
-- the aggregator to each group's original rows, emit
-- `maskedKey ++ aggRow`; then concatenate the tables in mask order.
-- The verified PySpark behaviors fall out of existing definitions:
-- empty input → `Database.groupBy` yields no groups, so zero rows;
-- duplicate masks → `flatMap` keeps both tables; data-null key cells
-- and mask markers are both `none`.
noncomputable def runGroupingSets {RowSchema KeySchema AggSchema : Schema}
    (instKeyEq : DecidableEq (Row KeySchema))
    (key : Expr (Row RowSchema) (Row KeySchema))
    (aggregator : Expr (Database RowSchema) (Row AggSchema))
    (masks : List (List Bool))
    (db : Database RowSchema) : Database (KeySchema ⊕ AggSchema) :=
  masks.flatMap (fun mask =>
    (@Database.groupBy _ _ instKeyEq
        (fun row =>
          Row.keepCells mask ((runExpr key row).getD (Row.allNull _)))
        db).filterMap (fun group =>
      (runExpr aggregator group.subDB).map (fun aggRow =>
        Row.append _ _ group.key aggRow)))

-- One pivot output cell per entry of `values`: aggregate the group's
-- rows whose pivot value equals the entry; an empty match yields NULL
-- directly (verified on 4.1.1 with `count`: null, not 0 — the cell is
-- not `f(∅)`).
noncomputable def pivotCells {RowSchema : Schema} {V AggValue : Type}
    [DecidableEq V] [PivotColName V]
    (pivotValue : Expr (Row RowSchema) V)
    (aggregator : Expr (Database RowSchema) AggValue)
    (groupRows : Database RowSchema) :
    (values : List (Option V)) →
    Row (values.map (fun v => (⟨PivotColName.render v, AggValue⟩ : Column)))
  | [] => ()
  | entry :: rest =>
      let matching := groupRows.filter
        (fun row => decide (runExpr pivotValue row = entry))
      ((if matching.isEmpty then none else runExpr aggregator matching),
       pivotCells pivotValue aggregator groupRows rest)

-- Note on the `@` syntax used in the groupBy case below:
--   Prefixing a constructor or function with `@` makes **all** its arguments
--   explicit, including implicit (`{...}`) and instance-implicit (`[...]`)
--   ones. In a pattern, this lets us *bind* those hidden arguments; at a
--   call site, it lets us *forward* them.
-- Why we need it for `groupBy`:
--   `DFOp.groupBy` is declared with an instance implicit `[DecidableEq
--   (Row K)]`. When we pattern-match on just `.groupBy key`, the key
--   schema `K` is still a metavariable at that point, so Lean's typeclass
--   search for `DecidableEq (Row K)` — needed by `Database.groupBy` —
--   gets stuck. By writing `@DFOp.groupBy _ _ inst key` we explicitly bind
--   the instance as `inst`, and then pass it through with
--   `@Database.groupBy _ _ inst key db`. This short-circuits the stuck
--   search by supplying the instance directly.
noncomputable def runDFOp : {InputKind OutputKind : DataKind} →
    DFOp InputKind OutputKind → InputKind.toType → OutputKind.toType
  -- filter: null predicate row → drop (Spark's WHERE semantics).
  | _, _, .filter expr,                    db  =>
      db.filter (fun row => (runExpr expr row).getD false)
  -- dropna: keep rows where ≥ threshold of the subset checks hold; a
  -- check evaluating to null counts as false (it cannot confirm
  -- non-nullness).
  | _, _, .dropna subsetChecks threshold,  db  =>
      db.filter (fun row =>
        decide (threshold ≤ subsetChecks.countP
          (fun check => (runExpr check row).getD false)))
  -- select: each row should map to some Row; null select-result (rare)
  -- drops the row.
  | _, _, .select expr,                    db  => db.filterMap (runExpr expr)
  -- withColumnUpdate: replace the named cell with `runExpr e row` (which
  -- is `Option β`); rows are preserved even when the new cell value is
  -- null (cell-level null, not row-level drop).
  | _, _, @DFOp.withColumnUpdate _ _ _ _ finder e, db =>
      db.map (fun row => Row.replaceCellAt finder.proof (runExpr e row) row)
  -- withColumnAdd: append a new cell holding `runExpr e row` at the
  -- schema tail. Rows are preserved even when the new cell is null.
  | _, _, .withColumnAdd _name e,          db =>
      db.map (fun row => Row.append _ _ row (runExpr e row, ()))
  -- fillna: type-preserving cell transform — null becomes `fillValue`.
  | _, _, @DFOp.fillna _ _ _ finder fillValue, db =>
      db.map (Row.transformAtCol finder.proof
        (fun cell => some (cell.getD fillValue)))
  -- replace: cells equal to `toReplace` become `newValue`; nulls stay.
  | _, _, @DFOp.replace _ _ _ instDecEq finder toReplace newValue, db =>
      letI := instDecEq
      db.map (Row.transformAtCol finder.proof
        (Option.map (fun v => if v = toReplace then newValue else v)))
  | _, _, @DFOp.distinct _ inst,           db  =>
      letI : DecidableEq _ := inst
      db.eraseDups
  -- groupBy: extract key via runExpr; null key falls back to the
  -- all-null `default` Row KeySchema (its own group).
  | _, _, @DFOp.groupBy _ _ inst e,        db  =>
      @Database.groupBy _ _ inst (fun row => (runExpr e row).getD (Row.allNull _)) db
  -- agg: aggregator may return `none` (e.g. min on empty/all-null
  -- group). filterMap drops those pairs (no result row for that key).
  | _, _, .agg aggregator,                 gdb =>
      gdb.filterMap (fun pair =>
        (runExpr aggregator pair.subDB).map (fun aggRow =>
          Row.append _ _ pair.key aggRow))
  -- aggAll: always exactly one output row (PySpark global-agg shape);
  -- a `none` aggregator result degrades to the all-null row instead of
  -- dropping it.
  | _, _, .aggAll aggregator,              db  =>
      [(runExpr aggregator db).getD (Row.allNull _)]
  | _, _, @DFOp.groupingSets _ _ _ instKeyEq key aggregator masks, db =>
      runGroupingSets instKeyEq key aggregator masks db
  | _, _, @DFOp.rollup _ KeySchema _ instKeyEq key aggregator, db =>
      runGroupingSets instKeyEq key aggregator
        (rollupKeepMasks KeySchema.length) db
  | _, _, @DFOp.cube _ KeySchema _ instKeyEq key aggregator, db =>
      runGroupingSets instKeyEq key aggregator
        (cubeKeepMasks KeySchema.length) db
  -- pivot: one row per key group, one cell per values entry.
  | _, _, @DFOp.pivot _ _ _ _ instKeyEq instValEq instRender
        key pivotValue values aggregator, db =>
      (@Database.groupBy _ _ instKeyEq
          (fun row => (runExpr key row).getD (Row.allNull _)) db).map
        (fun group =>
          Row.append _ _ group.key
            (@pivotCells _ _ _ instValEq instRender
              pivotValue aggregator group.subDB values))
  | _, _, .orderBy keys,                   db  =>
      db.mergeSort (fun r1 r2 =>
        SortKey.lexCompare keys r1 r2 != Ordering.gt)
  | _, _, .limit n,                        db  => db.take n
  | _, _, .offset n,                       db  => db.drop n
  -- dropDuplicates: same key-fallback as groupBy.
  | _, _, @DFOp.dropDuplicates _ _ inst keyExpr, db  =>
      (@Database.groupBy _ _ inst (fun row => (runExpr keyExpr row).getD (Row.allNull _))
        db).filterMap (·.subDB.head?)
  | _, _, .summary rows,                   _   => rows
  -- Schema-only ops: shape-preserving recopies, cell values untouched.
  | _, _, .drop name,                      db  => db.map (Row.dropAll name)
  | _, _, .withColumnRenamed oldName newName, db =>
      db.map (Row.renameAll oldName newName)
  | _, _, .withColumnsRenamed renames,     db  =>
      db.map (Row.renameAllFold renames)
  | _, _, .toDF names _arity,              db  =>
      db.map (Row.withNames names)
  -- melt: rows whose extractId yields `none` are dropped.
  | _, _, .melt extractId valueCols _ _,   db  =>
      db.flatMap (fun row =>
        match runExpr extractId row with
        | none       => []
        | some idRow =>
            valueCols.map (fun lblExpr =>
              Row.append _ _ idRow
                (some lblExpr.1, runExpr lblExpr.2 row, ())))
  -- stack: always exactly `rowExprs.length` output rows per input row.
  -- Row-building Exprs (consRow chains) never fail, so the `getD`
  -- fallback is dead for the standard idiom; it exists only for exotic
  -- row-typed Exprs (e.g. a udf returning none), where degrading to
  -- the all-null row keeps the verified row-count invariant.
  | _, _, .stack extractId rowExprs,       db  =>
      db.flatMap (fun row =>
        match runExpr extractId row with
        | none       => []
        | some idRow =>
            rowExprs.map (fun rowExpr =>
              Row.append _ _ idRow
                ((runExpr rowExpr row).getD (Row.allNull _))))
  -- explode family: null/none extractId drops the row (melt precedent).
  -- Null array (`none`) and empty array both yield no rows for the
  -- plain variants and one null-padded row for the outer variants; the
  -- element cells carry the `Option elemType` elements verbatim.
  | _, _, .explode extractId extractArray _, db =>
      db.flatMap (fun row =>
        match runExpr extractId row, runExpr extractArray row with
        | some idRow, some elems =>
            elems.map (fun elem => Row.append _ _ idRow (elem, ()))
        | _, _ => [])
  | _, _, .explodeOuter extractId extractArray _, db =>
      db.flatMap (fun row =>
        match runExpr extractId row with
        | none       => []
        | some idRow =>
            match runExpr extractArray row with
            | some (elem :: rest) =>
                (elem :: rest).map (fun e => Row.append _ _ idRow (e, ()))
            | _ => [Row.append _ _ idRow (none, ())])
  | _, _, .posexplode extractId extractArray _ _, db =>
      db.flatMap (fun row =>
        match runExpr extractId row, runExpr extractArray row with
        | some idRow, some elems =>
            elems.zipIdx.map (fun (elem, pos) =>
              Row.append _ _ idRow (some pos, elem, ()))
        | _, _ => [])
  | _, _, .posexplodeOuter extractId extractArray _ _, db =>
      db.flatMap (fun row =>
        match runExpr extractId row with
        | none       => []
        | some idRow =>
            match runExpr extractArray row with
            | some (elem :: rest) =>
                (elem :: rest).zipIdx.map (fun (e, pos) =>
                  Row.append _ _ idRow (some pos, e, ()))
            | _ => [Row.append _ _ idRow (none, none, ())])
  -- inline: a null struct element degrades to the all-null row, so its
  -- spliced cells are all null (matching PySpark).
  | _, _, .inline extractId extractArray, db =>
      db.flatMap (fun row =>
        match runExpr extractId row, runExpr extractArray row with
        | some idRow, some elems =>
            elems.map (fun elem =>
              Row.append _ _ idRow (elem.getD (Row.allNull _)))
        | _, _ => [])
  | _, _, .inlineOuter extractId extractArray, db =>
      db.flatMap (fun row =>
        match runExpr extractId row with
        | none       => []
        | some idRow =>
            match runExpr extractArray row with
            | some (elem :: rest) =>
                (elem :: rest).map (fun e =>
                  Row.append _ _ idRow (e.getD (Row.allNull _)))
            | _ => [Row.append _ _ idRow (Row.allNull _)])

noncomputable def runAction : {RowSchema : Schema} → {V : Type} →
    Action RowSchema V → Database RowSchema → V
  | _, _, .count,        db => db.length
  | _, _, .collect,      db => db
  | _, _, .reduce z f,   db => db.foldr f z
  | _, _, .first,        db => db.head?
  | _, _, .take n,       db => db.take n
  | _, _, .tail n,       db => db.drop (db.length - n)
  | _, _, .isEmpty,      db => db.isEmpty
  -- The three verified PySpark aliases run exactly as their originals.
  | _, _, .head n,       db => db.take n
  | _, _, .head?,        db => db.head?
  | _, _, .toLocalIterator, db => db

end LeanDBProof
