import LeanDBProof.Basic

open LeanDBProof

abbrev CountSchema (countName : ColName) : Schema :=
  [{ name := countName, type := Nat }]

def countAgg {RowSchema : Schema} (countName : ColName) :
    Expr (Database RowSchema) (Row (CountSchema countName)) :=
  Expr.consRow countName Expr.countAll Expr.nilRow

noncomputable def groupByCountRows {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName : ColName) (db : Database RowSchema) :
    Database (KeySchema ⊕ CountSchema countName) :=
  (Database.groupBy
      (fun row => (runExpr key row).getD (Row.allNull KeySchema)) db).map
    (fun pair =>
      Row.append KeySchema (CountSchema countName) pair.key
        (some pair.subDB.length, ()))

def groupByCountPipe {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName : ColName) :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ CountSchema countName)) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (countAgg countName)) Pipeline.nil)

noncomputable def GroupByCountBagRel {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName : ColName) (db : Database RowSchema)
    (out : Database (KeySchema ⊕ CountSchema countName)) : Prop :=
  List.Perm out (groupByCountRows key countName db)

theorem group_by_count_prefix_bag_rel
    {In : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (pref : Pipeline In (Database RowSchema)) (input : In)
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName : ColName) :
    GroupByCountBagRel key countName (runPipeline pref input)
      (runPipeline (groupByCountPipe key countName)
        (runPipeline pref input)) := by
  unfold GroupByCountBagRel groupByCountPipe groupByCountRows countAgg
  simp [runPipeline, runDFOp, runExpr]
