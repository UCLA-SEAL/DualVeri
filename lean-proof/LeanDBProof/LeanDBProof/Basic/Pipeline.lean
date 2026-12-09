import LeanDBProof.Basic.Op

namespace LeanDBProof

/-! ## 8. Type-aligned Pipeline

  `Pipeline In Out` is a typed pipeline that consumes a value of type `In` and
  produces a value of type `Out`. Each step is either a DFOp (data operator)
  or a Action (scalar reduction); arbitrary post-processing via `consMap`
  was removed in the restructure — any such logic lives inside Expr now.

  Two kinds of steps (constructors):
    - consOp   : one DFOp step (data-kind aware; crosses flat / grouped).
    - consAction : one Action step (flat Database → scalar).

  Type-parameter roles per constructor (all parameters are Type 0):
    nil       α              : identity — In and Out are the same type α.
    consOp    k, k', Out     : op goes k.toType → k'.toType;
                               tail goes k'.toType → Out.
    consAction  S, Mid, Out    : t goes Database S → Mid;
                               tail goes Mid → Out.
-/

inductive Pipeline : Type → Type → Type 1 where
  | nil {In : Type} : Pipeline In In
  | consOp   {InputKind OutputKind : DataKind} {Out : Type}
      (op : DFOp InputKind OutputKind)
      (rest : Pipeline OutputKind.toType Out) :
      Pipeline InputKind.toType Out
  | consAction {RowSchema : Schema} {Mid Out : Type}
      (t : Action RowSchema Mid) (rest : Pipeline Mid Out) :
      Pipeline (Database RowSchema) Out

/-! ## 8.1. Basic operations on Pipeline -/

def Pipeline.append : {In Mid Out : Type} →
    Pipeline In Mid → Pipeline Mid Out → Pipeline In Out
  | _, _, _, .nil, right => right
  | _, _, _, .consOp op rest, right => .consOp op (Pipeline.append rest right)
  | _, _, _, .consAction t rest, right => .consAction t (Pipeline.append rest right)

infixr:65 " +++ " => Pipeline.append

/-! ## 8.2. Pipeline execution -/

noncomputable def runPipeline : {In Out : Type} → Pipeline In Out → In → Out
  | _, _, .nil, x => x
  | _, _, .consOp op rest, db => runPipeline rest (runDFOp op db)
  | _, _, .consAction t rest, db => runPipeline rest (runAction t db)

/-! ## 9. Semantic equivalence -/

-- Two DFOps that produce the same output on every input
def DFOp.equiv {InputKind OutputKind : DataKind}
    (op opRewritten : DFOp InputKind OutputKind) : Prop :=
  ∀ (data : InputKind.toType),
    runDFOp op data = runDFOp opRewritten data

infix:50 " ≈ " => DFOp.equiv

-- Two Pipelines that produce the same result on every input
def Pipeline.equiv {In Out : Type} (xs ys : Pipeline In Out) : Prop :=
  ∀ (input : In), runPipeline xs input = runPipeline ys input

infix:50 " ≋ " => Pipeline.equiv

end LeanDBProof
