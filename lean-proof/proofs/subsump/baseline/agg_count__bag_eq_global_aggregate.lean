import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

noncomputable section

def aggCountSchema (countName : ColName) : Schema :=
  [{ name := countName, type := Nat }]

def aggCountRow (countName : ColName) {S : Schema} (D : Database S) :
    Row (aggCountSchema countName) :=
  (some D.length, ())

def aggCountExpr (countName : ColName) {S : Schema} :
    Expr (Database S) (Row (aggCountSchema countName)) :=
  Expr.consRow countName Expr.size Expr.nilRow

def aggCountOp (countName : ColName) {S : Schema} :
    DFOp (DataKind.flat S) (DataKind.flat (aggCountSchema countName)) :=
  DFOp.aggAll (aggCountExpr countName)

def AggCountBagRel {S : Schema} (countName : ColName) (D : Database S)
    (out : Database (aggCountSchema countName)) : Prop :=
  out.Perm [aggCountRow countName D]

theorem agg_count_prefix_bagRel {Input : Type} {S : Schema}
    (pref : Pipeline Input (Database S)) (input : Input)
    (countName : ColName) :
    let D := runPipeline pref input
    AggCountBagRel countName D (runDFOp (aggCountOp countName) D) := by
  intro D
  unfold AggCountBagRel aggCountOp aggCountExpr aggCountRow aggCountSchema
  simp [runDFOp, runExpr]

theorem agg_count_prefix_append_bagRel {Input : Type} {S : Schema}
    (pref : Pipeline Input (Database S)) (input : Input)
    (countName : ColName) :
    let D := runPipeline pref input
    AggCountBagRel countName D
      (runPipeline (pref +++ Pipeline.consOp (aggCountOp countName) Pipeline.nil)
        input) := by
  intro D
  rw [runPipeline_append]
  exact agg_count_prefix_bagRel pref input countName

end

end LeanDBProof
