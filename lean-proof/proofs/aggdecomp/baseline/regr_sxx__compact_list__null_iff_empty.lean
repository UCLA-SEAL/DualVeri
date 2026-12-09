import LeanDBProof.Basic
import LeanDBProof.Lemma.GroupBy
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

/-- The single result marker emitted by the `regr_sxx` aggregate when it is
    defined.  Its outer `Option (Row AggSchema)` is the aggregate nullness. -/
def AggSchema : Schema :=
  [{ name := "regr_sxx", type := Unit }]

/-- `compact_list` exposes the surviving aggregate rows, their multiplicity,
    and whether at least one survives. -/
def RecombineSchema (KeySchema : Schema) : Schema :=
  [ { name := "surviving_values", type := Database (KeySchema ⊕ AggSchema) },
    { name := "surviving_count", type := Nat },
    { name := "any_survive", type := Bool } ]

/-- Corrected sum of squares for `regr_sxx(x,x)`, before packaging it as a row.
    The expression uses the framework aggregate primitives. -/
def regr_sxxScalar {RowSchema : Schema} (colName : ColName) {α : Type}
    [Field α] [FindCol RowSchema colName α] :
    Expr (Database RowSchema) α :=
  Expr.sub (Expr.pairwiseAgg colName colName (fun x y : α => x * y))
    (Expr.mul (Expr.sum colName) (Expr.avg colName))

/-- The aggregate row expression.  The scalar computation controls the outer
    nullness; on a defined scalar result the row records the surviving value. -/
def regr_sxx {RowSchema : Schema} (colName : ColName) {α : Type}
    [Field α] [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row AggSchema) :=
  Expr.compose (regr_sxxScalar (RowSchema := RowSchema) colName (α := α))
    (Expr.lit ((some (), ()) : Row AggSchema))

/-- Compact the already materialized per-partition aggregate rows. -/
def compact_list {KeySchema : Schema}
    (rows : Database (KeySchema ⊕ AggSchema)) :
    Row (RecombineSchema KeySchema) :=
  (some rows, some rows.length, some (!rows.isEmpty), ())

/-- The stated relation: the global aggregate is null exactly when the compacted
    list of non-null per-partition aggregate rows is empty. -/
def null_iff_empty {KeySchema : Schema}
    (global : Option (Row AggSchema))
    (recombined : Row (RecombineSchema KeySchema)) : Prop :=
  match recombined with
  | (some surviving, some count, some anySurvive, ()) =>
      (global = none ↔ surviving = []) ∧
        count = surviving.length ∧ anySurvive = !surviving.isEmpty
  | _ => False

lemma regr_sxxScalar_none_iff_skipNull {RowSchema : Schema} {colName : ColName}
    {α : Type} [Field α] [FindCol RowSchema colName α]
    (db : Database RowSchema) :
    runExpr (regr_sxxScalar (RowSchema := RowSchema) colName (α := α)) db =
        none ↔
      db.skipNullColumn (FindCol.proof : ColumnRef RowSchema colName α) = [] := by
  simp [regr_sxxScalar, runExpr]
  constructor
  · intro h
    by_contra hn
    simp [hn] at h
  · intro h
    simp [h]

lemma regr_sxx_none_iff_skipNull {RowSchema : Schema} {colName : ColName}
    {α : Type} [Field α] [FindCol RowSchema colName α]
    (db : Database RowSchema) :
    runExpr (regr_sxx (RowSchema := RowSchema) colName (α := α)) db =
        none ↔
      db.skipNullColumn (FindCol.proof : ColumnRef RowSchema colName α) = [] := by
  rw [← regr_sxxScalar_none_iff_skipNull (RowSchema := RowSchema)
    (colName := colName) (α := α) db]
  cases h : runExpr (regr_sxxScalar (RowSchema := RowSchema) colName (α := α)) db
  · simp [regr_sxx, runExpr, h]
  · simp [regr_sxx, runExpr, h]

lemma skipNull_ne_nil_of_row {RowSchema : Schema} {colName : ColName}
    {α : Type} (proof : ColumnRef RowSchema colName α)
    {db : Database RowSchema} {r : Row RowSchema}
    (hr : r ∈ db) (hcell : Row.getCol proof r ≠ none) :
    db.skipNullColumn proof ≠ [] := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hcell
  intro hnil
  have hvMem : v ∈ db.skipNullColumn proof := by
    rw [Database.skipNullColumn, List.mem_filterMap]
    refine ⟨some v, ?_, rfl⟩
    rw [List.mem_map]
    exact ⟨r, hr, hv⟩
  rw [hnil] at hvMem
  cases hvMem

lemma exists_row_with_nonnull_of_skipNull_ne_nil {RowSchema : Schema}
    {colName : ColName} {α : Type} (proof : ColumnRef RowSchema colName α)
    {db : Database RowSchema} (hdb : db.skipNullColumn proof ≠ []) :
    ∃ r ∈ db, Row.getCol proof r ≠ none := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil (db.skipNullColumn proof) hdb
  rw [Database.skipNullColumn, List.mem_filterMap] at hv
  obtain ⟨oa, hoaMem, hoa⟩ := hv
  rw [List.mem_map] at hoaMem
  obtain ⟨r, hr, hget⟩ := hoaMem
  refine ⟨r, hr, ?_⟩
  intro hnone
  rw [← hget, hnone] at hoa
  cases hoa

lemma skipNull_eq_nil_of_subDB {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] {colName : ColName} {α : Type}
    (proof : ColumnRef RowSchema colName α)
    (keyFn : Row RowSchema → Row KeySchema) (db : Database RowSchema)
    {pair : KeyDBPair KeySchema RowSchema}
    (hpair : pair ∈ Database.groupBy keyFn db)
    (hdb : db.skipNullColumn proof = []) :
    pair.subDB.skipNullColumn proof = [] := by
  by_contra hsub
  obtain ⟨r, hrsub, hcell⟩ :=
    exists_row_with_nonnull_of_skipNull_ne_nil proof hsub
  have hrdb := Database.groupBy_subDB_subset keyFn db pair hpair r hrsub
  exact skipNull_ne_nil_of_row proof hrdb hcell hdb

lemma grouped_regr_sxx_rows_empty_iff {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] {colName : ColName} {α : Type}
    [Field α] [FindCol RowSchema colName α]
    (keyExpr : Expr (Row RowSchema) (Row KeySchema))
    (db : Database RowSchema) :
    runExpr (regr_sxx (RowSchema := RowSchema) colName (α := α)) db =
        none ↔
      runDFOp (DFOp.agg (KeySchema := KeySchema)
        (regr_sxx (RowSchema := RowSchema) colName (α := α)))
        (runDFOp (DFOp.groupBy keyExpr) db) = [] := by
  let proof : ColumnRef RowSchema colName α := FindCol.proof
  let keyFn : Row RowSchema → Row KeySchema :=
    fun row => (runExpr keyExpr row).getD (Row.allNull KeySchema)
  rw [regr_sxx_none_iff_skipNull]
  simp only [runDFOp]
  constructor
  · intro hdb
    apply List.filterMap_eq_nil_iff.mpr
    intro pair hpair
    have hsub : pair.subDB.skipNullColumn proof = [] :=
      skipNull_eq_nil_of_subDB proof keyFn db hpair hdb
    have hagg :
        runExpr (regr_sxx (RowSchema := RowSchema) colName (α := α))
          pair.subDB = none :=
      (regr_sxx_none_iff_skipNull (RowSchema := RowSchema)
        (colName := colName) (α := α) pair.subDB).2 hsub
    simp [hagg]
  · intro hrows
    by_contra hdb
    obtain ⟨r, hrdb, hcell⟩ :=
      exists_row_with_nonnull_of_skipNull_ne_nil proof hdb
    obtain ⟨pair, hpair, hrsub⟩ :=
      Database.groupBy_subDB_super keyFn db r hrdb
    have hsub : pair.subDB.skipNullColumn proof ≠ [] :=
      skipNull_ne_nil_of_row proof hrsub hcell
    have hagg_ne :
        runExpr (regr_sxx (RowSchema := RowSchema) colName (α := α))
          pair.subDB ≠ none := by
      intro hagg
      exact hsub ((regr_sxx_none_iff_skipNull (RowSchema := RowSchema)
        (colName := colName) (α := α) pair.subDB).1 hagg)
    obtain ⟨aggRow, haggRow⟩ := Option.ne_none_iff_exists'.mp hagg_ne
    have hnone := (List.filterMap_eq_nil_iff.mp hrows) pair hpair
    simp [haggRow] at hnone

/-- `regr_sxx` is globally null iff `compact_list` sees no non-null
    per-partition `regr_sxx` result after `groupBy` and `agg`. -/
theorem regr_sxx_compact_list_null_iff_empty {Input : Type}
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (pre : Pipeline Input (Database RowSchema)) (input : Input)
    (key : Expr (Row RowSchema) (Row KeySchema))
    (colName : ColName) {α : Type} [Field α]
    [FindCol RowSchema colName α] :
    null_iff_empty
      (runExpr (regr_sxx (RowSchema := RowSchema) colName (α := α))
        (runPipeline pre input))
      (compact_list
        (runPipeline
          (Pipeline.append pre
            (Pipeline.consOp (DFOp.groupBy key)
              (Pipeline.consOp
                (DFOp.agg (KeySchema := KeySchema)
                  (regr_sxx (RowSchema := RowSchema) colName (α := α)))
                Pipeline.nil)))
          input)) := by
  dsimp [null_iff_empty, compact_list]
  constructor
  · simpa [runPipeline_append] using
      grouped_regr_sxx_rows_empty_iff (RowSchema := RowSchema)
        (KeySchema := KeySchema) (colName := colName) (α := α) key
        (runPipeline pre input)
  · constructor <;> rfl

end LeanDBProof
