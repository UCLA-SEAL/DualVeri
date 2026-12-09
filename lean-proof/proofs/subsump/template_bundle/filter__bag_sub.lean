import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof
namespace PropertySkeleton.Bundle

noncomputable def filterSubsumpSpec {RowSchema : Schema}
    (pred : Expr (Row RowSchema) Bool) :
    SubsumpSpec (DataKind.flat RowSchema) (Database RowSchema) where
  op := Pipeline.consOp (DFOp.filter pred) Pipeline.nil
  rel := fun input output => output.Subperm input
  inv := by
    intro d
    change (List.filter (fun row => (runExpr pred row).getD false) d).Subperm d
    exact List.Sublist.subperm List.filter_sublist

theorem filter_pipeline_subsump {RowSchema : Schema}
    (pred : Expr (Row RowSchema) Bool) {PreInput : Type}
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    (runPipeline
        (pre +++ Pipeline.consOp (DFOp.filter pred) Pipeline.nil)
        input).Subperm
      (runPipeline pre input) := by
  exact (filterSubsumpSpec pred).replace pre input

end PropertySkeleton.Bundle
end LeanDBProof
