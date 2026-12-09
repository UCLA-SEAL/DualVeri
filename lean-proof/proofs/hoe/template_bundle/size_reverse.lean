import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def size_reverseLhs : Expr (List (Option Int)) Nat :=
  (Expr.reverse : Expr (List (Option Int)) (List (Option Int))).compose
    (Expr.size : Expr (List (Option Int)) Nat)

noncomputable def size_reverseRhs : Expr (List (Option Int)) Nat :=
  Expr.size

theorem size_reverse_funcEq : size_reverseLhs ≃ size_reverseRhs := by
  intro arr
  simp [size_reverseLhs, size_reverseRhs, runExpr]

noncomputable def size_reverse : HoePair (List (Option Int)) Nat where
  lhs := size_reverseLhs
  rhs := size_reverseRhs
  funcEq := size_reverse_funcEq

theorem size_reverse_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat
          (Schema.replaceAt
            (FindCol.proof
              (RowSchema := RowSchema)
              (name := col_name)
              (ColType := List (Option Int)))
            Nat)).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate col_name
              ((Expr.byName col_name).compose size_reverseLhs))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate col_name
              ((Expr.byName col_name).compose size_reverseRhs))
            Pipeline.nil +++
          post)
        input := by
  exact size_reverse.rewriteWithColumnUpdate col_name pre post input

theorem size_reverse_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Nat }])).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              ((Expr.byName in_name).compose size_reverseLhs))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              ((Expr.byName in_name).compose size_reverseRhs))
            Pipeline.nil +++
          post)
        input := by
  exact size_reverse.rewriteWithColumnAdd in_name out_name pre post input

theorem size_reverse_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat [{ name := out_name, type := Nat }]).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.select
              (Expr.consRow out_name
                ((Expr.byName in_name).compose size_reverseLhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.select
              (Expr.consRow out_name
                ((Expr.byName in_name).compose size_reverseRhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  exact size_reverse.rewriteSelect in_name out_name pre post input

theorem size_reverse_orderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [Ord Nat]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.orderBy
              [SortKey.byExpr
                ((Expr.byName in_name).compose size_reverseLhs)
                ascending])
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.orderBy
              [SortKey.byExpr
                ((Expr.byName in_name).compose size_reverseRhs)
                ascending])
            Pipeline.nil +++
          post)
        input := by
  exact size_reverse.rewriteOrderBy in_name ascending pre post input

theorem size_reverse_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := out_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.grouped [{ name := out_name, type := Nat }] RowSchema).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.groupBy
              (Expr.consRow out_name
                ((Expr.byName in_name).compose size_reverseLhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.groupBy
              (Expr.consRow out_name
                ((Expr.byName in_name).compose size_reverseRhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  exact size_reverse.rewriteGroupBy in_name out_name pre post input

theorem size_reverse_dropDuplicates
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
                ((Expr.byName in_name).compose size_reverseLhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.dropDuplicates
              (Expr.consRow key_name
                ((Expr.byName in_name).compose size_reverseRhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  exact size_reverse.rewriteDropDuplicates in_name key_name pre post input
