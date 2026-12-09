import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

abbrev CollectListSchema (outName : ColName) (α : Type) : Schema :=
  [{ name := outName, type := List α }]

noncomputable def collectListRow {RowSchema : Schema}
    {name : ColName} {α : Type} [FindCol RowSchema name α]
    (outName : ColName) (D : Database RowSchema) :
    Row (CollectListSchema outName α) :=
  (some (D.skipNullColumn
    (FindCol.proof (RowSchema := RowSchema) (name := name) (ColType := α))), ())

def OneCollectListRow {RowSchema : Schema}
    {name : ColName} {α : Type} [FindCol RowSchema name α]
    (outName : ColName) (D : Database RowSchema)
    (out : Database (CollectListSchema outName α)) : Prop :=
  out.Perm [collectListRow (name := name) outName D]

def aggCollectListOp {RowSchema : Schema}
    (name outName : ColName) (α : Type) [FindCol RowSchema name α] :
    DFOp (DataKind.flat RowSchema) (DataKind.flat (CollectListSchema outName α)) :=
  DFOp.aggAll
    (Expr.consRow outName (Expr.collectList (RowSchema := RowSchema) name)
      Expr.nilRow)

theorem agg_collect_list_pipeline_bagrel
    {In : Type} {RowSchema : Schema}
    {name outName : ColName} {α : Type}
    [FindCol RowSchema name α]
    (pref : Pipeline In (Database RowSchema)) (input : In) :
    OneCollectListRow (name := name) outName (runPipeline pref input)
      (runPipeline
        (pref +++
          Pipeline.consOp (aggCollectListOp (RowSchema := RowSchema) name outName α)
            Pipeline.nil)
        input) := by
  rw [runPipeline_append]
  simp only [OneCollectListRow, collectListRow, aggCollectListOp]
  rfl

end LeanDBProof
