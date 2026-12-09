import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

def size_negative_filter_except_original_is_zeroLhs :
    Expr (List (Option Int)) Nat :=
  (Expr.arrayExcept
      (Expr.filter Expr.id
        (Expr.lt Expr.id (Expr.lit (some (0 : Int)))))
      Expr.id).compose Expr.size

def size_negative_filter_except_original_is_zeroRhs :
    Expr (List (Option Int)) Nat :=
  Expr.lit 0

set_option linter.flexible false in
theorem size_negative_filter_except_original_is_zero_funcEq :
    size_negative_filter_except_original_is_zeroLhs ≃
      size_negative_filter_except_original_is_zeroRhs := by
  intro xs
  simp [size_negative_filter_except_original_is_zeroLhs,
    size_negative_filter_except_original_is_zeroRhs, runExpr]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  rw [List.mem_eraseDups, List.mem_filter] at ha
  rcases ha with ⟨hmem, hp⟩
  simp [hmem] at hp

def size_negative_filter_except_original_is_zero :
    HoePair (List (Option Int)) Nat where
  lhs := size_negative_filter_except_original_is_zeroLhs
  rhs := size_negative_filter_except_original_is_zeroRhs
  funcEq := size_negative_filter_except_original_is_zero_funcEq

theorem size_negative_filter_except_original_is_zero_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Nat)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              size_negative_filter_except_original_is_zero.lhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              size_negative_filter_except_original_is_zero.rhs))
          Pipeline.nil +++
        post)
      input :=
  size_negative_filter_except_original_is_zero.rewriteWithColumnUpdate
    col_name pre post input

theorem size_negative_filter_except_original_is_zero_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (RowSchema ⊕ [{ name := out_name, type := Nat }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              size_negative_filter_except_original_is_zero.lhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              size_negative_filter_except_original_is_zero.rhs))
          Pipeline.nil +++
        post)
      input :=
  size_negative_filter_except_original_is_zero.rewriteWithColumnAdd
    in_name out_name pre post input

theorem size_negative_filter_except_original_is_zero_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Nat }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                size_negative_filter_except_original_is_zero.lhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                size_negative_filter_except_original_is_zero.rhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  size_negative_filter_except_original_is_zero.rewriteSelect
    in_name out_name pre post input

theorem size_negative_filter_except_original_is_zero_orderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                size_negative_filter_except_original_is_zero.lhs)
              ascending])
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                size_negative_filter_except_original_is_zero.rhs)
              ascending])
          Pipeline.nil +++
        post)
      input :=
  size_negative_filter_except_original_is_zero.rewriteOrderBy
    in_name ascending pre post input

theorem size_negative_filter_except_original_is_zero_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := out_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Nat }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                size_negative_filter_except_original_is_zero.lhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                size_negative_filter_except_original_is_zero.rhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  size_negative_filter_except_original_is_zero.rewriteGroupBy
    in_name out_name pre post input

theorem size_negative_filter_except_original_is_zero_dropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := key_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                size_negative_filter_except_original_is_zero.lhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                size_negative_filter_except_original_is_zero.rhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  size_negative_filter_except_original_is_zero.rewriteDropDuplicates
    in_name key_name pre post input

end LeanDBProof
