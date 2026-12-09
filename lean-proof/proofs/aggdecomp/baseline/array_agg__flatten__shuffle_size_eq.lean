import LeanDBProof.Lemma

namespace LeanDBProof

abbrev AggSchema (α : Type) : Schema :=
  [{ name := "array_agg", type := List α }]

abbrev RecombineSchema (α : Type) : Schema :=
  [{ name := "flatten", type := List α }]

def array_agg {RowSchema : Schema} (colName : ColName) {α : Type}
    [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row (AggSchema α)) :=
  Expr.consRow "array_agg"
    (Expr.collectList (RowSchema := RowSchema) colName (ColType := α))
    Expr.nilRow

def aggColRef {KeySchema : Schema} {α : Type} :
    ColumnRef (KeySchema ⊕ AggSchema α) "array_agg" (List α) :=
  ColumnRef.appendRight KeySchema ColumnRef.head

def flatten {KeySchema : Schema} {α : Type} :
    Database (KeySchema ⊕ AggSchema α) → Row (RecombineSchema α) :=
  fun db =>
    (some ((db.filterMap (fun row => Row.getCol aggColRef row)).flatten), ())

def aggArraySize {α : Type} : Option (Row (AggSchema α)) → Nat
  | some (some xs, ()) => xs.length
  | _ => 0

def recombinedArraySize {α : Type} : Row (RecombineSchema α) → Nat
  | (some xs, ()) => xs.length
  | (none, ()) => 0

def shuffle_size_eq {α : Type}
    (global : Option (Row (AggSchema α)))
    (recombined : Row (RecombineSchema α)) : Prop :=
  aggArraySize global = recombinedArraySize recombined

private theorem run_array_agg {RowSchema : Schema} (colName : ColName)
    {α : Type} [FindCol RowSchema colName α]
    (db : Database RowSchema) :
    runExpr (array_agg (RowSchema := RowSchema) colName (α := α)) db =
      some
        (some
          (db.skipNullColumn
            (FindCol.proof (RowSchema := RowSchema) (name := colName))),
        ()) := by
  rfl

private theorem get_agg_appended {KeySchema : Schema} {α : Type}
    (keyRow : Row KeySchema) (xs : List α) :
    Row.getCol (aggColRef (KeySchema := KeySchema) (α := α))
      (Row.append KeySchema (AggSchema α) keyRow (some xs, ())) =
        some xs := by
  rw [aggColRef, Row.getCol_appendRight]
  rfl

private theorem agg_filterMap_eq {RowSchema KeySchema : Schema}
    (colName : ColName) {α : Type} [FindCol RowSchema colName α]
    (groups : GroupedDatabase KeySchema RowSchema) :
    List.filterMap (fun row => Row.getCol aggColRef row)
      (List.filterMap
        (fun pair =>
          Option.map
            (fun aggRow => Row.append KeySchema (AggSchema α) pair.key aggRow)
            (runExpr
              (array_agg (RowSchema := RowSchema) colName (α := α))
              pair.subDB))
        groups) =
    groups.map
      (fun pair => pair.subDB.skipNullColumn
        (FindCol.proof (RowSchema := RowSchema) (name := colName))) := by
  induction groups with
  | nil => rfl
  | cons pair rest ih =>
      rw [List.filterMap_cons, run_array_agg]
      change
        List.filterMap (fun row => Row.getCol aggColRef row)
          (Row.append KeySchema (AggSchema α) pair.key
            (some (pair.subDB.skipNullColumn
              (FindCol.proof (RowSchema := RowSchema) (name := colName))), ()) ::
            List.filterMap
              (fun pair =>
                Option.map
                  (fun aggRow =>
                    Row.append KeySchema (AggSchema α) pair.key aggRow)
                  (runExpr
                    (array_agg (RowSchema := RowSchema) colName (α := α))
                    pair.subDB))
              rest) =
          pair.subDB.skipNullColumn
            (FindCol.proof (RowSchema := RowSchema) (name := colName)) ::
          List.map
            (fun pair => pair.subDB.skipNullColumn
              (FindCol.proof (RowSchema := RowSchema) (name := colName)))
            rest
      rw [List.filterMap_cons, get_agg_appended, ih]

theorem array_agg_flatten_shuffle_size_eq
    {Input : Type} {RowSchema KeySchema : Schema} (colName : ColName)
    {α : Type} [FindCol RowSchema colName α]
    [DecidableEq (Row KeySchema)]
    (pre : Pipeline Input (Database RowSchema)) (input : Input)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    shuffle_size_eq
      (runExpr (array_agg (RowSchema := RowSchema) colName (α := α))
        (runPipeline pre input))
      (flatten (KeySchema := KeySchema) (α := α)
        (runPipeline
          (Pipeline.append pre
            (Pipeline.consOp (DFOp.groupBy key)
              (Pipeline.consOp
                (DFOp.agg
                  (array_agg (RowSchema := RowSchema) colName (α := α)))
                Pipeline.nil)))
          input)) := by
  let db : Database RowSchema := runPipeline pre input
  let keyFun : Row RowSchema → Row KeySchema :=
    fun row => (runExpr key row).getD (Row.allNull KeySchema)
  let colRef : ColumnRef RowSchema colName α :=
    FindCol.proof (RowSchema := RowSchema) (name := colName)
  have hperm :
      (((Database.groupBy keyFun db).map
        (fun pair => pair.subDB.skipNullColumn colRef)).flatten).Perm
        (db.skipNullColumn colRef) := by
    exact Database.skipNullColumn_groupBy_perm colRef keyFun db
  have hlen :
      (db.skipNullColumn colRef).length =
        (((Database.groupBy keyFun db).map
          (fun pair => pair.subDB.skipNullColumn colRef)).flatten).length := by
    exact hperm.length_eq.symm
  simpa [shuffle_size_eq, aggArraySize, recombinedArraySize, flatten,
    runPipeline_append, runPipeline, runDFOp, agg_filterMap_eq,
    db, keyFun, colRef] using hlen

end LeanDBProof
