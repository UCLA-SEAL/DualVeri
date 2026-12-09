import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

set_option linter.flexible false

noncomputable def size_zero_null_aware_partition_vs_sizeLhs :
    Expr (List (Option Int)) Nat :=
  Expr.add
    (Expr.compose
      (Expr.filter Expr.id
        (Expr.eq Expr.id (Expr.lit (some (0 : Int)))))
      Expr.size)
    (Expr.compose
      (Expr.filter Expr.id
        (Expr.or Expr.isNull
          (Expr.ne Expr.id (Expr.lit (some (0 : Int))))))
      Expr.size)

noncomputable def size_zero_null_aware_partition_vs_sizeRhs :
    Expr (List (Option Int)) Nat :=
  Expr.size

theorem size_zero_null_aware_partition_vs_size_funcEq :
    size_zero_null_aware_partition_vs_sizeLhs ≃
      size_zero_null_aware_partition_vs_sizeRhs := by
  intro xs
  simp [size_zero_null_aware_partition_vs_sizeLhs,
    size_zero_null_aware_partition_vs_sizeRhs, runExpr]
  induction xs with
  | nil => simp
  | cons a xs ih =>
      cases a with
      | none =>
          simp
          omega
      | some v =>
          by_cases h : v = 0
          · subst v
            simp
            omega
          · simp [h]
            omega

noncomputable def size_zero_null_aware_partition_vs_size :
    HoePair (List (Option Int)) Nat where
  lhs := size_zero_null_aware_partition_vs_sizeLhs
  rhs := size_zero_null_aware_partition_vs_sizeRhs
  funcEq := size_zero_null_aware_partition_vs_size_funcEq

theorem size_zero_null_aware_partition_vs_size_rewriteWithColumnUpdate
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
              size_zero_null_aware_partition_vs_sizeLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              size_zero_null_aware_partition_vs_sizeRhs))
          Pipeline.nil +++
        post)
      input :=
  size_zero_null_aware_partition_vs_size.rewriteWithColumnUpdate
    col_name pre post input

theorem size_zero_null_aware_partition_vs_size_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Nat }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              size_zero_null_aware_partition_vs_sizeLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              size_zero_null_aware_partition_vs_sizeRhs))
          Pipeline.nil +++
        post)
      input :=
  size_zero_null_aware_partition_vs_size.rewriteWithColumnAdd
    in_name out_name pre post input

theorem size_zero_null_aware_partition_vs_size_rewriteSelect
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
                size_zero_null_aware_partition_vs_sizeLhs)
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
                size_zero_null_aware_partition_vs_sizeRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  size_zero_null_aware_partition_vs_size.rewriteSelect
    in_name out_name pre post input

theorem size_zero_null_aware_partition_vs_size_rewriteOrderBy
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
                size_zero_null_aware_partition_vs_sizeLhs)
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
                size_zero_null_aware_partition_vs_sizeRhs)
              ascending])
          Pipeline.nil +++
        post)
      input :=
  size_zero_null_aware_partition_vs_size.rewriteOrderBy
    in_name ascending pre post input

theorem size_zero_null_aware_partition_vs_size_rewriteGroupBy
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
                size_zero_null_aware_partition_vs_sizeLhs)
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
                size_zero_null_aware_partition_vs_sizeRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  size_zero_null_aware_partition_vs_size.rewriteGroupBy
    in_name out_name pre post input

theorem size_zero_null_aware_partition_vs_size_rewriteDropDuplicates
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
                size_zero_null_aware_partition_vs_sizeLhs)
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
                size_zero_null_aware_partition_vs_sizeRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  size_zero_null_aware_partition_vs_size.rewriteDropDuplicates
    in_name key_name pre post input
