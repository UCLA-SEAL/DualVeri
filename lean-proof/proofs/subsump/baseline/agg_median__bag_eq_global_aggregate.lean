import LeanDBProof.Basic

namespace LeanDBProof

variable {In : Type} {RowSchema : Schema}
variable (pref : Pipeline In (Database RowSchema))
variable (input : In)
variable (inName outName : ColName)
variable {α : Type} [Field α] [LinearOrder α] [FindCol RowSchema inName α]

def aggMedianExpr : Expr (Database RowSchema)
    (Row [{ name := outName, type := α }]) :=
  Expr.consRow outName (Expr.median inName) Expr.nilRow

def aggMedianOp : DFOp (.flat RowSchema)
    (.flat [{ name := outName, type := α }]) :=
  DFOp.aggAll (aggMedianExpr (RowSchema := RowSchema) inName outName)

def aggMedianBagRel (db : Database RowSchema)
    (out : Database [{ name := outName, type := α }]) : Prop :=
  List.Perm out
    [((runExpr (aggMedianExpr (RowSchema := RowSchema) inName outName) db).getD
      (Row.allNull [{ name := outName, type := α }]))]

theorem test :
    let db := runPipeline pref input
    aggMedianBagRel (RowSchema := RowSchema) inName outName db
      (runDFOp (aggMedianOp (RowSchema := RowSchema) inName outName) db) := by
  intro db
  simp [aggMedianBagRel, aggMedianOp, runDFOp]

end LeanDBProof
