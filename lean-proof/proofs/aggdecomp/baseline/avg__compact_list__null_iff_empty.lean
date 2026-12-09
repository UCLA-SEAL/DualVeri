import LeanDBProof.Lemma

namespace LeanDBProof

abbrev AggSchema (avgName : ColName) (α : Type) : Schema :=
  [{ name := avgName, type := α }]

abbrev RecombineSchema (α : Type) : Schema :=
  [ { name := "values", type := List α },
    { name := "count", type := Nat },
    { name := "any", type := Bool }]

def avg {RowSchema : Schema} (colName avgName : ColName)
    {α : Type} [Field α] [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row (AggSchema avgName α)) :=
  Expr.consRow avgName (Expr.avg colName) Expr.nilRow

def avgRef (KeySchema : Schema) (avgName : ColName) (α : Type) :
    ColumnRef (KeySchema ⊕ AggSchema avgName α) avgName α :=
  ColumnRef.appendRight KeySchema (ColumnRef.head :
    ColumnRef (AggSchema avgName α) avgName α)

def compact_list {KeySchema : Schema} (avgName : ColName) {α : Type} :
    Database (KeySchema ⊕ AggSchema avgName α) → Row (RecombineSchema α) :=
  fun db =>
    let vals := db.filterMap (Row.getCol (avgRef KeySchema avgName α))
    (some vals, some vals.length, some (!vals.isEmpty), ())

def compactValues {α : Type} (r : Row (RecombineSchema α)) : Option (List α) :=
  r.1

def globalAvg {avgName : ColName} {α : Type} :
    Option (Row (AggSchema avgName α)) → Option α
  | some r => Row.getCol (ColumnRef.head :
      ColumnRef (AggSchema avgName α) avgName α) r
  | none => none

def null_iff_empty {avgName : ColName} {α : Type} :
    Option (Row (AggSchema avgName α)) → Row (RecombineSchema α) → Prop :=
  fun global recombined => globalAvg global = none ↔
    compactValues recombined = some []

theorem grouped_skipNull_empty_iff {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] {name : ColName} {α : Type}
    (proof : ColumnRef RowSchema name α) (db : Database RowSchema)
    (k : Row RowSchema → Row KeySchema) :
    (∀ p ∈ Database.groupBy k db, p.subDB.skipNullColumn proof = []) ↔
      db.skipNullColumn proof = [] := by
  constructor
  · intro h
    have hperm := Database.skipNullColumn_groupBy_perm proof k db
    have hflat : ((Database.groupBy k db).map
        (fun pair => pair.subDB.skipNullColumn proof)).flatten = [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
      exact h p hp
    rw [hflat] at hperm
    exact hperm.symm.eq_nil
  · intro hdb p hp
    have hperm := Database.skipNullColumn_groupBy_perm proof k db
    rw [hdb] at hperm
    have hflat : ((Database.groupBy k db).map
        (fun pair => pair.subDB.skipNullColumn proof)).flatten = [] :=
      hperm.eq_nil
    rw [List.flatten_eq_nil_iff] at hflat
    exact hflat (p.subDB.skipNullColumn proof)
      (List.mem_map.mpr ⟨p, hp, rfl⟩)

theorem avg_compact_list_null_iff_empty_db
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (colName avgName : ColName) {α : Type} [Field α]
    [FindCol RowSchema colName α]
    (db : Database RowSchema) (key : Expr (Row RowSchema) (Row KeySchema)) :
    null_iff_empty
      (runExpr (avg colName avgName) db)
      (compact_list (KeySchema := KeySchema) avgName
        (runDFOp (DFOp.agg (avg colName avgName))
          (runDFOp (DFOp.groupBy key) db))) := by
  unfold null_iff_empty globalAvg compactValues compact_list
  simpa [runDFOp, avg, runExpr, avgRef, Row.getCol_appendRight,
      Row.getCol] using
    (grouped_skipNull_empty_iff
      (FindCol.proof (RowSchema := RowSchema) (name := colName)
        (ColType := α)) db
      (fun row => (runExpr key row).getD (Row.allNull KeySchema))).symm

theorem avg_compact_list_null_iff_empty
    {Input : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] (colName avgName : ColName)
    {α : Type} [Field α] [FindCol RowSchema colName α]
    (pre : Pipeline Input (Database RowSchema)) (input : Input)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    null_iff_empty
      (runExpr (avg colName avgName) (runPipeline pre input))
      (compact_list (KeySchema := KeySchema) avgName
        (runPipeline
          (pre +++ Pipeline.consOp (DFOp.groupBy key)
            (Pipeline.consOp (DFOp.agg (avg colName avgName))
              Pipeline.nil)) input)) := by
  rw [runPipeline_append]
  exact avg_compact_list_null_iff_empty_db colName avgName
    (runPipeline pre input) key

end LeanDBProof
