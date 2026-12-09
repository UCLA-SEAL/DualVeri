import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def array_except_self_is_empty_sizeLhs :
    Expr (List (Option Int)) Nat :=
  (Expr.arrayExcept Expr.id Expr.id).compose Expr.size

noncomputable def array_except_self_is_empty_sizeRhs :
    Expr (List (Option Int)) Nat :=
  Expr.lit (0 : Nat)

theorem array_except_self_is_empty_size_funcEq :
    array_except_self_is_empty_sizeLhs ≃
      array_except_self_is_empty_sizeRhs := by
  intro x
  simp [array_except_self_is_empty_sizeLhs,
    array_except_self_is_empty_sizeRhs, runExpr]
  have hfilter :
      List.filter (fun e : Option Int => !decide (e ∈ x)) x = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro a ha
    simp at ha
  simp [hfilter]

noncomputable def array_except_self_is_empty_size :
    HoePair (List (Option Int)) Nat where
  lhs := array_except_self_is_empty_sizeLhs
  rhs := array_except_self_is_empty_sizeRhs
  funcEq := array_except_self_is_empty_size_funcEq

theorem array_except_self_is_empty_size_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt (FindCol.proof (name := col_name)) Nat)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              array_except_self_is_empty_sizeLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              array_except_self_is_empty_sizeRhs))
          Pipeline.nil +++
        post)
      input := by
  exact array_except_self_is_empty_size.rewriteWithColumnUpdate
    col_name pre post input

theorem array_except_self_is_empty_size_rewriteWithColumnAdd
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
            ((Expr.byName in_name).compose array_except_self_is_empty_sizeLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose array_except_self_is_empty_sizeRhs))
          Pipeline.nil +++
        post)
      input := by
  exact array_except_self_is_empty_size.rewriteWithColumnAdd
    in_name out_name pre post input

theorem array_except_self_is_empty_size_rewriteSelect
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
              ((Expr.byName in_name).compose array_except_self_is_empty_sizeLhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose array_except_self_is_empty_sizeRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact array_except_self_is_empty_size.rewriteSelect
    in_name out_name pre post input

theorem array_except_self_is_empty_size_rewriteOrderBy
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
              ((Expr.byName in_name).compose array_except_self_is_empty_sizeLhs)
              ascending])
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose array_except_self_is_empty_sizeRhs)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact array_except_self_is_empty_size.rewriteOrderBy
    in_name ascending pre post input

theorem array_except_self_is_empty_size_rewriteGroupBy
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
              ((Expr.byName in_name).compose array_except_self_is_empty_sizeLhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose array_except_self_is_empty_sizeRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact array_except_self_is_empty_size.rewriteGroupBy
    in_name out_name pre post input

theorem array_except_self_is_empty_size_rewriteDropDuplicates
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
              ((Expr.byName in_name).compose array_except_self_is_empty_sizeLhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose array_except_self_is_empty_sizeRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact array_except_self_is_empty_size.rewriteDropDuplicates
    in_name key_name pre post input
