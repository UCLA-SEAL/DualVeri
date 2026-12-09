import LeanDBProof.Lemma

open LeanDBProof

namespace LeanDBProof

abbrev AggSchema (outName : ColName) (α : Type) : Schema :=
  [{ name := outName, type := List α }]

abbrev RecombineSchema (outName : ColName) (α : Type) : Schema :=
  [{ name := outName, type := List α }]

def someExpr {ρ β : Type} (e : Expr ρ β) : Expr ρ (Option β) :=
  Expr.elementAt
    (Expr.arrayCompact (Expr.consArr e (Expr.nilArr)))
    (Expr.lit (0 : ℤ))

def array_agg {RowSchema : Schema} (colName outName : ColName) {α : Type}
    [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row (AggSchema outName α)) :=
  Expr.pair
    (someExpr (Expr.collectList (RowSchema := RowSchema) colName))
    (Expr.lit ())

def aggValueRef (KeySchema : Schema) (outName : ColName) (α : Type) :
    ColumnRef (KeySchema ⊕ AggSchema outName α) outName (List α) :=
  ColumnRef.appendRight (Suffix := AggSchema outName α) KeySchema
    ColumnRef.head

def flatten {KeySchema : Schema} (outName : ColName) (α : Type) :
    Database (KeySchema ⊕ AggSchema outName α) →
      Row (RecombineSchema outName α) :=
  fun db =>
    (some ((db.filterMap fun row =>
      Row.getCol (aggValueRef KeySchema outName α) row).flatten), ())

def array_size_global {outName : ColName} {α : Type} :
    Option (Row (AggSchema outName α)) → Nat
  | some (some xs, ()) => xs.length
  | _ => 0

def array_size_recombined {outName : ColName} {α : Type} :
    Row (RecombineSchema outName α) → Nat
  | (some xs, ()) => xs.length
  | _ => 0

def size_eq {outName : ColName} {α : Type}
    (global : Option (Row (AggSchema outName α)))
    (recombined : Row (RecombineSchema outName α)) : Prop :=
  array_size_global global = array_size_recombined recombined

def groupAggPipe {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (colName outName : ColName) {α : Type}
    [FindCol RowSchema colName α] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ AggSchema outName α)) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (array_agg (RowSchema := RowSchema)
      colName outName)) Pipeline.nil)

theorem array_agg_size {RowSchema : Schema} (colName outName : ColName)
    {α : Type} [FindCol RowSchema colName α]
    (db : Database RowSchema) :
    array_size_global
      (runExpr (array_agg (RowSchema := RowSchema) colName outName) db) =
    (db.skipNullColumn
      (FindCol.proof (RowSchema := RowSchema) (name := colName)
        (ColType := α))).length := by
  rfl

theorem run_groupAggPipe_eq {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (colName outName : ColName) {α : Type}
    [FindCol RowSchema colName α] (db : Database RowSchema) :
    runPipeline (groupAggPipe (KeySchema := KeySchema)
      key colName outName) db =
      (Database.groupBy
        (fun row => (runExpr key row).getD (Row.allNull KeySchema))
        db).filterMap
        (fun pair =>
          some (Row.append KeySchema (AggSchema outName α) pair.key
            (some (pair.subDB.skipNullColumn
              (FindCol.proof (RowSchema := RowSchema)
                (name := colName) (ColType := α))), ()))) := by
  rfl

theorem flatten_groupAgg_size {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (colName outName : ColName) {α : Type}
    [FindCol RowSchema colName α] (db : Database RowSchema) :
    array_size_recombined (flatten (KeySchema := KeySchema) outName α
      (runPipeline (groupAggPipe (KeySchema := KeySchema)
        key colName outName) db)) =
    (((Database.groupBy
      (fun row => (runExpr key row).getD (Row.allNull KeySchema)) db).map
      (fun pair => pair.subDB.skipNullColumn
        (FindCol.proof (RowSchema := RowSchema) (name := colName)
          (ColType := α)))).flatten).length := by
  simp [flatten, array_size_recombined, run_groupAggPipe_eq,
    aggValueRef, Row.getCol_appendRight, Row.getCol]

theorem array_agg_flatten_size_eq {In : Type}
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (pre : Pipeline In (Database RowSchema)) (input : In)
    (key : Expr (Row RowSchema) (Row KeySchema))
    (colName outName : ColName) {α : Type}
    [FindCol RowSchema colName α] :
    size_eq
      (runExpr (array_agg (RowSchema := RowSchema) colName outName)
        (runPipeline pre input))
      (flatten (KeySchema := KeySchema) outName α
        (runPipeline (pre +++ groupAggPipe key colName outName) input)) := by
  unfold size_eq
  rw [runPipeline_append]
  rw [array_agg_size]
  rw [flatten_groupAgg_size]
  let db : Database RowSchema := runPipeline pre input
  let keyFun : Row RowSchema → Row KeySchema :=
    fun row => (runExpr key row).getD (Row.allNull KeySchema)
  let colRef : ColumnRef RowSchema colName α :=
    FindCol.proof (RowSchema := RowSchema) (name := colName)
      (ColType := α)
  have hperm :
      (((Database.groupBy keyFun db).map
        (fun pair => pair.subDB.skipNullColumn colRef)).flatten).Perm
        (db.skipNullColumn colRef) := by
    simpa [keyFun, db, colRef] using
      (Database.skipNullColumn_groupBy_perm (KeySchema := KeySchema)
        colRef keyFun db)
  exact (List.Perm.length_eq hperm).symm

end LeanDBProof
