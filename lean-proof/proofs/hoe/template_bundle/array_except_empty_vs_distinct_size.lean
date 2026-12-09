import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

private theorem optionIntBEq_eq : (Option.instBEq : BEq (Option Int)) =
    instBEqOfDecidableEq := by
  ext x y
  cases x <;> cases y <;> simp

noncomputable def array_except_empty_vs_distinct_sizeLhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.arrayExcept Expr.id (Expr.arrayRepeat (Expr.lit (0 : Int))
      (Expr.lit (0 : Int))))
    Expr.size

noncomputable def array_except_empty_vs_distinct_sizeRhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose Expr.arrayDistinct Expr.size

theorem array_except_empty_vs_distinct_size_funcEq :
    array_except_empty_vs_distinct_sizeLhs ≃
      array_except_empty_vs_distinct_sizeRhs := by
  intro xs
  simp [array_except_empty_vs_distinct_sizeLhs,
    array_except_empty_vs_distinct_sizeRhs, runExpr]
  rw [optionIntBEq_eq]

noncomputable def array_except_empty_vs_distinct_size :
    HoePair (List (Option Int)) Nat where
  lhs := array_except_empty_vs_distinct_sizeLhs
  rhs := array_except_empty_vs_distinct_sizeRhs
  funcEq := array_except_empty_vs_distinct_size_funcEq

theorem array_except_empty_vs_distinct_size_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type} (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat (Schema.replaceAt
      (FindCol.proof (RowSchema := RowSchema) (name := col_name)) Nat)).toType
      PostOutput) (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.withColumnUpdate col_name
      ((Expr.byName col_name).compose array_except_empty_vs_distinct_sizeLhs))
      Pipeline.nil +++ post) input =
    runPipeline (pre +++ Pipeline.consOp (DFOp.withColumnUpdate col_name
      ((Expr.byName col_name).compose array_except_empty_vs_distinct_sizeRhs))
      Pipeline.nil +++ post) input :=
  array_except_empty_vs_distinct_size.rewriteWithColumnUpdate col_name pre post
    input

theorem array_except_empty_vs_distinct_size_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat
      (RowSchema ⊕ [{ name := out_name, type := Nat }])).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.withColumnAdd out_name
      ((Expr.byName in_name).compose array_except_empty_vs_distinct_sizeLhs))
      Pipeline.nil +++ post) input =
    runPipeline (pre +++ Pipeline.consOp (DFOp.withColumnAdd out_name
      ((Expr.byName in_name).compose array_except_empty_vs_distinct_sizeRhs))
      Pipeline.nil +++ post) input :=
  array_except_empty_vs_distinct_size.rewriteWithColumnAdd in_name out_name pre
    post input

theorem array_except_empty_vs_distinct_size_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat
      [{ name := out_name, type := Nat }]).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.select (Expr.consRow out_name
      ((Expr.byName in_name).compose array_except_empty_vs_distinct_sizeLhs)
      Expr.nilRow)) Pipeline.nil +++ post) input =
    runPipeline (pre +++ Pipeline.consOp (DFOp.select (Expr.consRow out_name
      ((Expr.byName in_name).compose array_except_empty_vs_distinct_sizeRhs)
      Expr.nilRow)) Pipeline.nil +++ post) input :=
  array_except_empty_vs_distinct_size.rewriteSelect in_name out_name pre post
    input

theorem array_except_empty_vs_distinct_size_orderBy
    {RowSchema : Schema} {PreInput PostOutput : Type} (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))] (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.orderBy [SortKey.byExpr
      ((Expr.byName in_name).compose array_except_empty_vs_distinct_sizeLhs)
      ascending]) Pipeline.nil +++ post) input =
    runPipeline (pre +++ Pipeline.consOp (DFOp.orderBy [SortKey.byExpr
      ((Expr.byName in_name).compose array_except_empty_vs_distinct_sizeRhs)
      ascending]) Pipeline.nil +++ post) input :=
  array_except_empty_vs_distinct_size.rewriteOrderBy in_name ascending pre post
    input

theorem array_except_empty_vs_distinct_size_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := out_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.grouped [{ name := out_name, type := Nat }]
      RowSchema).toType PostOutput) (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.groupBy (Expr.consRow out_name
      ((Expr.byName in_name).compose array_except_empty_vs_distinct_sizeLhs)
      Expr.nilRow)) Pipeline.nil +++ post) input =
    runPipeline (pre +++ Pipeline.consOp (DFOp.groupBy (Expr.consRow out_name
      ((Expr.byName in_name).compose array_except_empty_vs_distinct_sizeRhs)
      Expr.nilRow)) Pipeline.nil +++ post) input :=
  array_except_empty_vs_distinct_size.rewriteGroupBy in_name out_name pre post
    input

theorem array_except_empty_vs_distinct_size_dropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := key_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.dropDuplicates
      (Expr.consRow key_name ((Expr.byName in_name).compose
      array_except_empty_vs_distinct_sizeLhs) Expr.nilRow)) Pipeline.nil +++ post)
      input =
    runPipeline (pre +++ Pipeline.consOp (DFOp.dropDuplicates
      (Expr.consRow key_name ((Expr.byName in_name).compose
      array_except_empty_vs_distinct_sizeRhs) Expr.nilRow)) Pipeline.nil +++ post)
      input :=
  array_except_empty_vs_distinct_size.rewriteDropDuplicates in_name key_name pre
    post input
