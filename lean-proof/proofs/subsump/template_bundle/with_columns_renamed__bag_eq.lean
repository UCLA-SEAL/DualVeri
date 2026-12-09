import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof
namespace PropertySkeleton.Bundle

def withColumnsRenamedSubsumpSpec
    {RowSchema : Schema} (renames : List (ColName × ColName)) :
    SubsumpSpec (.flat RowSchema)
      (Database (Schema.renameAllFold renames RowSchema)) :=
  { op := Pipeline.consOp (DFOp.withColumnsRenamed renames) Pipeline.nil
    rel := fun d out =>
      List.Perm (List.map (Row.renameAllFold renames) d) out
    inv := by
      intro d
      simp [runPipeline, runDFOp] }

theorem withColumnsRenamed_prefix_perm
    {PreInput : Type} {RowSchema : Schema}
    (renames : List (ColName × ColName))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    List.Perm
      (List.map (Row.renameAllFold renames) (runPipeline pre input))
      (runPipeline
        (pre +++ (withColumnsRenamedSubsumpSpec renames).op) input) := by
  exact (withColumnsRenamedSubsumpSpec renames).replace pre input

end PropertySkeleton.Bundle
end LeanDBProof
