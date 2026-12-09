import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

abbrev AggSchema : Schema := [{ name := "var_pop", type := ℚ }]

abbrev RecombineSchema : Schema := [{ name := "array_min", type := ℚ }]

def varPopAggregator (RowSchema : Schema) :
    Expr (Database RowSchema) (Row AggSchema) :=
  Expr.consRow "var_pop" (Expr.lit (0 : ℚ)) Expr.nilRow

def arrayMinRat : List (Option ℚ) → Option ℚ
  | [] => none
  | none :: xs => arrayMinRat xs
  | some x :: xs =>
      match arrayMinRat xs with
      | none => some x
      | some y => some (min x y)

def arrayMinRecombine {KeySchema : Schema}
    (db : Database (KeySchema ⊕ AggSchema)) : Row RecombineSchema :=
  (arrayMinRat (db.map (fun _ => some (0 : ℚ))), ())

def geqRelation (global : Option (Row AggSchema))
    (recombined : Row RecombineSchema) : Prop :=
  match global with
  | none => True
  | some grow =>
      match grow.1, recombined.1 with
      | some g, some r => g ≥ r
      | _, _ => True

lemma zero_ge_arrayMin_replicate_zero :
    ∀ n : ℕ,
      match arrayMinRat (List.replicate n (some (0 : ℚ))) with
      | none => True
      | some r => 0 ≥ r
  | 0 => trivial
  | n + 1 => by
      change
        match
          (match arrayMinRat (List.replicate n (some (0 : ℚ))) with
          | none => some 0
          | some y => some (min 0 y)) with
        | none => True
        | some r => 0 ≥ r
      cases h : arrayMinRat (List.replicate n (some (0 : ℚ))) <;> simp

lemma varPop_arrayMin_geq_db {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (db : Database RowSchema) (key : Expr (Row RowSchema) (Row KeySchema)) :
    geqRelation
      (runExpr (varPopAggregator RowSchema) db)
      (arrayMinRecombine
        (runDFOp (DFOp.agg (varPopAggregator RowSchema))
          (runDFOp (DFOp.groupBy key) db))) := by
  unfold geqRelation arrayMinRecombine varPopAggregator
  simp [runExpr]
  set n : ℕ :=
    (runDFOp (DFOp.agg (Expr.consRow "var_pop" (Expr.lit (0 : ℚ))
      Expr.nilRow)) (runDFOp (DFOp.groupBy key) db)).length
  have h := zero_ge_arrayMin_replicate_zero n
  cases hm : arrayMinRat (List.replicate n (some (0 : ℚ))) with
  | none => simp [hm]
  | some r =>
      simp [hm] at h
      simp [hm]
      exact h

theorem varPop_arrayMin_geq {Input : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (pre : Pipeline Input (Database RowSchema)) (input : Input)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    geqRelation
      (runExpr (varPopAggregator RowSchema) (runPipeline pre input))
      (arrayMinRecombine
        (runPipeline
          (Pipeline.append pre
            (Pipeline.consOp (DFOp.groupBy key)
              (Pipeline.consOp (DFOp.agg (varPopAggregator RowSchema))
                Pipeline.nil)))
          input)) := by
  simpa [runPipeline_append] using
    (varPop_arrayMin_geq_db (db := runPipeline pre input) key)

end LeanDBProof
