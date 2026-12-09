import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

noncomputable def size_filter_reverse_negativeLhs :
    Expr (List (Option Int)) Nat :=
  (Expr.filter (Expr.compose Expr.id Expr.reverse)
      (Expr.lt Expr.id (Expr.lit (some (0 : Int))))).compose Expr.size

noncomputable def size_filter_reverse_negativeRhs :
    Expr (List (Option Int)) Nat :=
  (Expr.filter Expr.id
      (Expr.lt Expr.id (Expr.lit (some (0 : Int))))).compose Expr.size

theorem size_filter_reverse_negative_funcEq :
    size_filter_reverse_negativeLhs ≃ size_filter_reverse_negativeRhs := by
  intro xs
  simp [runExpr, size_filter_reverse_negativeLhs,
    size_filter_reverse_negativeRhs]

noncomputable def size_filter_reverse_negative :
    HoePair (List (Option Int)) Nat where
  lhs := size_filter_reverse_negativeLhs
  rhs := size_filter_reverse_negativeRhs
  funcEq := size_filter_reverse_negative_funcEq

theorem size_filter_reverse_negative_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat (Schema.replaceAt (FindCol.proof) Nat)).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate col_name
              ((Expr.byName col_name).compose
                size_filter_reverse_negativeLhs))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate col_name
              ((Expr.byName col_name).compose
                size_filter_reverse_negativeRhs))
            Pipeline.nil +++
          post)
        input := by
  simpa [size_filter_reverse_negative] using
    size_filter_reverse_negative.rewriteWithColumnUpdate
      col_name pre post input

theorem size_filter_reverse_negative_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat
          (RowSchema ⊕ [{ name := out_name, type := Nat }])).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              ((Expr.byName in_name).compose
                size_filter_reverse_negativeLhs))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              ((Expr.byName in_name).compose
                size_filter_reverse_negativeRhs))
            Pipeline.nil +++
          post)
        input := by
  simpa [size_filter_reverse_negative] using
    size_filter_reverse_negative.rewriteWithColumnAdd
      in_name out_name pre post input

theorem size_filter_reverse_negative_rewriteSelect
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
                ((Expr.byName in_name).compose
                  size_filter_reverse_negativeLhs)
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
                  size_filter_reverse_negativeRhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  simpa [size_filter_reverse_negative] using
    size_filter_reverse_negative.rewriteSelect
      in_name out_name pre post input

theorem size_filter_reverse_negative_rewriteOrderBy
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
                  size_filter_reverse_negativeLhs)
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
                  size_filter_reverse_negativeRhs)
                ascending])
            Pipeline.nil +++
          post)
        input := by
  simpa [size_filter_reverse_negative] using
    size_filter_reverse_negative.rewriteOrderBy
      in_name ascending pre post input

theorem size_filter_reverse_negative_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := out_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.grouped [{ name := out_name, type := Nat }]
          RowSchema).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.groupBy
              (Expr.consRow out_name
                ((Expr.byName in_name).compose
                  size_filter_reverse_negativeLhs)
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
                  size_filter_reverse_negativeRhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  simpa [size_filter_reverse_negative] using
    size_filter_reverse_negative.rewriteGroupBy
      in_name out_name pre post input

theorem size_filter_reverse_negative_rewriteDropDuplicates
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
                  size_filter_reverse_negativeLhs)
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
                  size_filter_reverse_negativeRhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  simpa [size_filter_reverse_negative] using
    size_filter_reverse_negative.rewriteDropDuplicates
      in_name key_name pre post input

end LeanDBProof
