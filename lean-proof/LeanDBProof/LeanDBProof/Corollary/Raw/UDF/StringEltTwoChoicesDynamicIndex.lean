import LeanDBProof.PropertySkeleton.Raw.UDF

namespace LeanDBProof.Corollary.Raw.UDF
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # UDF instance: `string_elt_two_choices_dynamic_index`
    (null-branching)

  Catalog entry: `string_elt_two_choices_dynamic_index`.

  - `builtin_call`: `elt(i, a, b)` — pick `a` if `i = 1`, `b` if
    `i = 2`, else null; null index yields null.
  - `udf_lambda`: `lambda i, a, b: None if i is None else
    (a if i == 1 else (b if i == 2 else None))`.

  Like `int_nvl2_select_string_arms`, this inspects the index's
  nullness, so it is modelled directly rather than via the `UdfPair*`
  skeleton:

  - builtin: nested `when (i == 1) a (when (i == 2) b null)`. A null
    `i` makes `Expr.eq` return null, which `when` propagates — matching
    the lambda's `None if i is None`.
  - UDF: the nullable `Expr.udf` returns the chosen (possibly-null) arm.

  Both sides have type `Expr (Row EltSchema) String`; the column-level
  equivalence closes by case analysis on the index cell, then lifts to
  a pipeline-level rewrite. -/

abbrev EltSchema : Schema :=
  [⟨"i", Int⟩, ⟨"a", String⟩, ⟨"b", String⟩]

/-- Builtin `elt(i, a, b)` via nested `when`. -/
def eltBuiltin : Expr (Row EltSchema) String :=
  Expr.when (Expr.eq (Expr.byName "i") (Expr.lit 1)) (Expr.byName "a")
    (Expr.when (Expr.eq (Expr.byName "i") (Expr.lit 2)) (Expr.byName "b")
      Expr.null)

/-- UDF `fun i a b => None if i is None else
    (a if i==1 else (b if i==2 else None))`. -/
def eltUdf : Expr (Row EltSchema) String :=
  Expr.udf "string_elt_two_choices_dynamic_index"
    (fun (r : Row EltSchema) =>
      match r.1 with
      | none   => none
      | some i =>
          if i == 1 then r.2.1 else if i == 2 then r.2.2.1 else none)

/-- Column-level equivalence: by cases on the index cell. -/
theorem elt_funcEq : eltBuiltin ≃ eltUdf := by
  intro row
  obtain ⟨i, a, b, u⟩ := row
  cases i <;> rfl

/-- Append `elt(i, a, b)` as a new String column `out_name`. -/
theorem udf_string_elt_two_choices_dynamic_index_appendCol
    {PreInput PostOutput : Type} (out_name : ColName)
    (pre : Pipeline PreInput (DataKind.flat EltSchema).toType)
    (post : Pipeline
              (DataKind.flat (EltSchema ⊕ [⟨out_name, String⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name eltBuiltin)
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name eltUdf)
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_withColumnAdd_equiv_of_funext out_name elt_funcEq)
    pre post input

end LeanDBProof.Corollary.Raw.UDF
