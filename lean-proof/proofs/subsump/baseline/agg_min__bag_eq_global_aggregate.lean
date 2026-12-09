import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

noncomputable def aggMinExpr {RowSchema : Schema}
    (inputCol outputCol : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema inputCol α] :
    Expr (Database RowSchema) (Row [⟨outputCol, α⟩]) :=
  Expr.consRow outputCol (Expr.min inputCol) Expr.nilRow

noncomputable def aggMinOp {RowSchema : Schema}
    (inputCol outputCol : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema inputCol α] :
    DFOp (.flat RowSchema) (.flat [⟨outputCol, α⟩]) :=
  DFOp.aggAll (aggMinExpr inputCol outputCol)

def AggMinOneRowRel {RowSchema : Schema}
    (inputCol outputCol : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema inputCol α]
    (db : Database RowSchema)
    (out : Database [⟨outputCol, α⟩]) : Prop :=
  List.Perm out [(runExpr (Expr.min inputCol) db, ())]

theorem agg_min_prefix_one_row {In : Type} {RowSchema : Schema}
    (inputCol outputCol : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema inputCol α]
    (pre : Pipeline In (Database RowSchema)) (input : In) :
    AggMinOneRowRel inputCol outputCol (runPipeline pre input)
      (runPipeline
        (pre +++
          Pipeline.consOp
            (aggMinOp (RowSchema := RowSchema) inputCol outputCol)
            Pipeline.nil)
        input) := by
  rw [runPipeline_append]
  simp [AggMinOneRowRel, aggMinOp, aggMinExpr, runPipeline,
    runDFOp, runExpr]

end LeanDBProof
