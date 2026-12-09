import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

/-- The per-row cell substitution performed by `DFOp.replace`. -/
def replaceRowTransform {RowSchema : Schema} {name : ColName} {α : Type}
    [DecidableEq α] [finder : FindCol RowSchema name α]
    (toReplace newValue : α) : Row RowSchema → Row RowSchema :=
  Row.transformAtCol finder.proof
    (Option.map fun v => if v = toReplace then newValue else v)

/-- Bag relation for `replace`: the output is exactly the input mapped rowwise. -/
def replaceBagRel {RowSchema : Schema} {name : ColName} {α : Type}
    [DecidableEq α] [finder : FindCol RowSchema name α]
    (toReplace newValue : α)
    (input output : Database RowSchema) : Prop :=
  List.Perm output
    (List.map (replaceRowTransform (name := name) toReplace newValue) input)

/--
After any workload prefix producing a database, appending the genuine `replace`
operator yields precisely the multiset obtained by applying its row transform to
each row of the prefix result.
-/
theorem replace_prefix_bagRel
    {In : Type} {RowSchema : Schema}
    (pre : Pipeline In (Database RowSchema)) (input : In)
    (name : ColName) {α : Type} [DecidableEq α]
    [finder : FindCol RowSchema name α]
    (toReplace newValue : α) :
    replaceBagRel (name := name) toReplace newValue
      (runPipeline pre input)
      (runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.replace name toReplace newValue)
          Pipeline.nil)
        input) := by
  rw [runPipeline_append]
  unfold replaceBagRel replaceRowTransform
  exact List.Perm.refl _

end LeanDBProof
