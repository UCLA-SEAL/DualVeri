import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace GroupByCollectSetProof

def aggSchema (aggName : ColName) (ColType : Type) : Schema :=
  [{ name := aggName, type := List ColType }]

def collectSetAgg {RowSchema : Schema} (valueName aggName : ColName)
    (ColType : Type) [DecidableEq ColType]
    [FindCol RowSchema valueName ColType] :
    Expr (Database RowSchema) (Row (aggSchema aggName ColType)) :=
  Expr.consRow aggName
    (Expr.collectSet (RowSchema := RowSchema) (name := valueName)
      (ColType := ColType))
    (Expr.nilRow : Expr (Database RowSchema) (Row []))

def groupByCollectSetOp {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) (ColType : Type) [DecidableEq ColType]
    [FindCol RowSchema valueName ColType] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ aggSchema aggName ColType)) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg
      (collectSetAgg (RowSchema := RowSchema) valueName aggName ColType))
      Pipeline.nil)

noncomputable def groupKey {RowSchema KeySchema : Schema}
    (key : Expr (Row RowSchema) (Row KeySchema)) (row : Row RowSchema) :
    Row KeySchema :=
  (runExpr key row).getD (Row.allNull KeySchema)

noncomputable def groupByCollectSetRows {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) (ColType : Type) [DecidableEq ColType]
    [FindCol RowSchema valueName ColType] (db : Database RowSchema) :
    Database (KeySchema ⊕ aggSchema aggName ColType) :=
  List.filterMap
    (fun pair =>
      Option.map
        (fun aggRow =>
          Row.append KeySchema (aggSchema aggName ColType) pair.key aggRow)
        (runExpr (collectSetAgg (RowSchema := RowSchema) valueName aggName
          ColType) pair.subDB))
    (Database.groupBy (groupKey key) db)

noncomputable def groupByCollectSetRel {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) (ColType : Type) [DecidableEq ColType]
    [FindCol RowSchema valueName ColType]
    (db : Database RowSchema)
    (out : Database (KeySchema ⊕ aggSchema aggName ColType)) : Prop :=
  out.Perm (groupByCollectSetRows key valueName aggName ColType db)

theorem collectSetAgg_eq {RowSchema : Schema} {valueName aggName : ColName}
    {ColType : Type} [DecidableEq ColType]
    [FindCol RowSchema valueName ColType] (db : Database RowSchema) :
    runExpr (collectSetAgg (RowSchema := RowSchema) valueName aggName
      ColType) db =
      some (some ((Database.skipNullColumn db
        (FindCol.proof (RowSchema := RowSchema) (name := valueName)
          (ColType := ColType))).eraseDups), ()) := by
  rfl

theorem groupByCollectSet_inv {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) (ColType : Type) [DecidableEq ColType]
    [FindCol RowSchema valueName ColType] :
    ∀ db : Database RowSchema,
      groupByCollectSetRel key valueName aggName ColType db
        (runPipeline
          (groupByCollectSetOp key valueName aggName ColType) db) := by
  intro db
  unfold groupByCollectSetRel groupByCollectSetRows groupByCollectSetOp
  unfold groupKey collectSetAgg aggSchema
  simp [runPipeline, runDFOp]

noncomputable def groupByCollectSetSpec {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) (ColType : Type) [DecidableEq ColType]
    [FindCol RowSchema valueName ColType] :
    SubsumpSpec (DataKind.flat RowSchema)
      (Database (KeySchema ⊕ aggSchema aggName ColType)) where
  op := groupByCollectSetOp key valueName aggName ColType
  rel := groupByCollectSetRel key valueName aggName ColType
  inv := groupByCollectSet_inv key valueName aggName ColType

theorem group_by_collect_set_bag {PreInput : Type}
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) (ColType : Type) [DecidableEq ColType]
    [FindCol RowSchema valueName ColType]
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    groupByCollectSetRel key valueName aggName ColType
      (runPipeline pre input)
      (runPipeline
        (pre +++ (groupByCollectSetSpec key valueName aggName ColType).op)
        input) := by
  exact (groupByCollectSetSpec key valueName aggName ColType).replace pre input

end GroupByCollectSetProof
