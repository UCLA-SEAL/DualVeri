import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def size_flatten_pair_transform_vs_double_flattenLhs :
    Expr (List (Option Int)) Nat :=
  (((Expr.transform Expr.id
      (Expr.consArr Expr.id (Expr.consArr Expr.id Expr.nilArr))).compose
    (Expr.arrayCompact Expr.id)).compose Expr.flatten).compose Expr.size

noncomputable def size_flatten_pair_transform_vs_double_flattenRhs :
    Expr (List (Option Int)) Nat :=
  (((Expr.consArr Expr.id
      (Expr.consArr Expr.id Expr.nilArr)).compose
    (Expr.arrayCompact Expr.id)).compose Expr.flatten).compose Expr.size

theorem size_flatten_pair_transform_vs_double_flatten_funcEq :
    size_flatten_pair_transform_vs_double_flattenLhs ≃
      size_flatten_pair_transform_vs_double_flattenRhs := by
  intro input
  unfold size_flatten_pair_transform_vs_double_flattenLhs
  unfold size_flatten_pair_transform_vs_double_flattenRhs
  simp [runExpr]
  induction input with
  | nil => simp
  | cons x xs ih =>
      simp [ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

noncomputable def size_flatten_pair_transform_vs_double_flatten :
    HoePair (List (Option Int)) Nat where
  lhs := size_flatten_pair_transform_vs_double_flattenLhs
  rhs := size_flatten_pair_transform_vs_double_flattenRhs
  funcEq := size_flatten_pair_transform_vs_double_flatten_funcEq

theorem size_flatten_pair_transform_vs_double_flatten_withColumnUpdate :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (col_name : ColName)
      [FindCol RowSchema col_name (List (Option Int))]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post :
        Pipeline
          (DataKind.flat (Schema.replaceAt FindCol.proof Nat)).toType
          PostOutput)
      (input : PreInput),
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate col_name
              ((Expr.byName col_name).compose
                size_flatten_pair_transform_vs_double_flatten.lhs))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate col_name
              ((Expr.byName col_name).compose
                size_flatten_pair_transform_vs_double_flatten.rhs))
            Pipeline.nil +++
          post)
        input :=
  size_flatten_pair_transform_vs_double_flatten.rewriteWithColumnUpdate

theorem size_flatten_pair_transform_vs_double_flatten_withColumnAdd :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name out_name : ColName)
      [FindCol RowSchema in_name (List (Option Int))]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post :
        Pipeline
          (DataKind.flat
            (RowSchema ⊕ [{ name := out_name, type := Nat }])).toType
          PostOutput)
      (input : PreInput),
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              ((Expr.byName in_name).compose
                size_flatten_pair_transform_vs_double_flatten.lhs))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              ((Expr.byName in_name).compose
                size_flatten_pair_transform_vs_double_flatten.rhs))
            Pipeline.nil +++
          post)
        input :=
  size_flatten_pair_transform_vs_double_flatten.rewriteWithColumnAdd

theorem size_flatten_pair_transform_vs_double_flatten_select :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name out_name : ColName)
      [FindCol RowSchema in_name (List (Option Int))]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post :
        Pipeline
          (DataKind.flat [{ name := out_name, type := Nat }]).toType
          PostOutput)
      (input : PreInput),
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.select
              (Expr.consRow out_name
                ((Expr.byName in_name).compose
                  size_flatten_pair_transform_vs_double_flatten.lhs)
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
                  size_flatten_pair_transform_vs_double_flatten.rhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input :=
  size_flatten_pair_transform_vs_double_flatten.rewriteSelect

theorem size_flatten_pair_transform_vs_double_flatten_orderBy :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name : ColName)
      [FindCol RowSchema in_name (List (Option Int))]
      [Ord Nat]
      (ascending : Bool)
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
      (input : PreInput),
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.orderBy
              [SortKey.byExpr
                ((Expr.byName in_name).compose
                  size_flatten_pair_transform_vs_double_flatten.lhs)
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
                  size_flatten_pair_transform_vs_double_flatten.rhs)
                ascending])
            Pipeline.nil +++
          post)
        input :=
  size_flatten_pair_transform_vs_double_flatten.rewriteOrderBy

theorem size_flatten_pair_transform_vs_double_flatten_groupBy :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name out_name : ColName)
      [FindCol RowSchema in_name (List (Option Int))]
      [DecidableEq (Row [{ name := out_name, type := Nat }])]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post :
        Pipeline
          (DataKind.grouped [{ name := out_name, type := Nat }]
            RowSchema).toType
          PostOutput)
      (input : PreInput),
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.groupBy
              (Expr.consRow out_name
                ((Expr.byName in_name).compose
                  size_flatten_pair_transform_vs_double_flatten.lhs)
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
                  size_flatten_pair_transform_vs_double_flatten.rhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input :=
  size_flatten_pair_transform_vs_double_flatten.rewriteGroupBy

theorem size_flatten_pair_transform_vs_double_flatten_dropDuplicates :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name key_name : ColName)
      [FindCol RowSchema in_name (List (Option Int))]
      [DecidableEq (Row [{ name := key_name, type := Nat }])]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
      (input : PreInput),
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.dropDuplicates
              (Expr.consRow key_name
                ((Expr.byName in_name).compose
                  size_flatten_pair_transform_vs_double_flatten.lhs)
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
                  size_flatten_pair_transform_vs_double_flatten.rhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input :=
  size_flatten_pair_transform_vs_double_flatten.rewriteDropDuplicates
