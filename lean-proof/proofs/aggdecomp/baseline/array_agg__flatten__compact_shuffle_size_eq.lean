import LeanDBProof.Lemma.GroupBy
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

def AggSchema (outName : ColName) (α : Type) : Schema :=
  [{ name := outName, type := List (Option α) }]

def RecombineSchema (outName : ColName) (α : Type) : Schema :=
  [{ name := outName, type := List (Option α) }]

def aggArrayRef (outName : ColName) (α : Type) :
    ColumnRef (AggSchema outName α) outName (List (Option α)) :=
  ColumnRef.head

def array_agg {RowSchema : Schema} (colName outName : ColName) {α : Type}
    [FindCol RowSchema colName (Option α)] :
    Expr (Database RowSchema) (Row (AggSchema outName α)) :=
  Expr.consRow outName (Expr.collectList colName) Expr.nilRow

def flattenedArrayRef (KeySchema : Schema) (outName : ColName) (α : Type) :
    ColumnRef (KeySchema ⊕ AggSchema outName α) outName (List (Option α)) :=
  ColumnRef.appendRight KeySchema (aggArrayRef outName α)

def flatten {KeySchema : Schema} (outName : ColName) {α : Type} :
    Database (KeySchema ⊕ AggSchema outName α) →
      Row (RecombineSchema outName α) :=
  fun db =>
    (some ((db.skipNullColumn
      (flattenedArrayRef KeySchema outName α)).flatten), ())

def compactShuffleSizeList {α : Type} (xs : Option (List (Option α))) : Nat :=
  match xs with
  | none => 0
  | some xs => (xs.filterMap id).length

def compactShuffleSizeGlobal (outName : ColName) {α : Type} :
    Option (Row (AggSchema outName α)) → Nat
  | none => 0
  | some row => compactShuffleSizeList (Row.getCol (aggArrayRef outName α) row)

def compactShuffleSizeRecombined (outName : ColName) {α : Type} :
    Row (RecombineSchema outName α) → Nat :=
  fun row => compactShuffleSizeList (Row.getCol (aggArrayRef outName α) row)

def compact_shuffle_size_eq (outName : ColName) {α : Type}
    (global : Option (Row (AggSchema outName α)))
    (recombined : Row (RecombineSchema outName α)) : Prop :=
  compactShuffleSizeGlobal outName global =
    compactShuffleSizeRecombined outName recombined

lemma filterMap_id_length_eq_of_perm {α : Type} {xs ys : List (Option α)}
    (h : xs.Perm ys) :
    (xs.filterMap id).length = (ys.filterMap id).length :=
  (h.filterMap id).length_eq

set_option linter.flexible false in
theorem array_agg_flatten_compact_shuffle_size_eq
    {Input : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (pre : Pipeline Input (Database RowSchema)) (input : Input)
    (key : Expr (Row RowSchema) (Row KeySchema))
    (colName outName : ColName) {α : Type}
    [FindCol RowSchema colName (Option α)] :
    compact_shuffle_size_eq outName
      (runExpr (array_agg colName outName (α := α))
        (runPipeline pre input))
      (flatten (KeySchema := KeySchema) outName
        (runPipeline
          (pre +++ Pipeline.consOp (DFOp.groupBy key)
            (Pipeline.consOp
              (DFOp.agg (array_agg colName outName (α := α)))
              Pipeline.nil))
          input)) := by
  let db : Database RowSchema := runPipeline pre input
  let keyFun : Row RowSchema → Row KeySchema :=
    fun row => (runExpr key row).getD (Row.allNull KeySchema)
  let proof : ColumnRef RowSchema colName (Option α) := FindCol.proof
  have hperm :
      (((Database.groupBy keyFun db).map
        (fun pair => pair.subDB.skipNullColumn proof)).flatten).Perm
        (db.skipNullColumn proof) := by
    simpa [keyFun] using
      (Database.skipNullColumn_groupBy_perm proof keyFun db)
  have hlen :
      ((db.skipNullColumn proof).filterMap id).length =
        ((((Database.groupBy keyFun db).map
          (fun pair => pair.subDB.skipNullColumn proof)).flatten).filterMap
          id).length :=
    (filterMap_id_length_eq_of_perm hperm).symm
  have hlen' :
      (List.filterMap (fun x => x)
        (List.filterMap (fun x => Row.getCol proof x)
          (runPipeline pre input))).length =
        (List.map
          (List.length ∘ (List.filterMap fun x => x) ∘
            fun x => List.filterMap (fun x => Row.getCol proof x)
              x.subDB)
          (Database.groupBy keyFun (runPipeline pre input))).sum := by
    simpa [Database.skipNullColumn_eq, db, keyFun, proof] using hlen
  simp [compact_shuffle_size_eq, compactShuffleSizeGlobal,
    compactShuffleSizeRecombined, flatten, compactShuffleSizeList, array_agg,
    runPipeline_append, runPipeline, runDFOp, runExpr, Row.getCol_appendRight,
    Database.skipNullColumn_eq, AggSchema, aggArrayRef, flattenedArrayRef,
    Row.getCol]
  exact hlen'

end LeanDBProof
