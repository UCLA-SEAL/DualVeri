import LeanDBProof.PropertySkeleton.Bundle.UDF

namespace LeanDBProof

open PropertySkeleton.Bundle

noncomputable def int_bitwise_not_twos_complement_identityBuiltin :
    Expr Int Int :=
  Expr.bitwiseNot

noncomputable def int_bitwise_not_twos_complement_identityUdf :
    Expr Int Int :=
  Expr.udf "int_bitwise_not_twos_complement_identity"
    (fun x => some (-x - 1))

theorem int_bitwise_not_twos_complement_identity_funcEq :
    ∀ x,
      runExpr int_bitwise_not_twos_complement_identityUdf x =
        runExpr int_bitwise_not_twos_complement_identityBuiltin x := by
  intro x
  simp [int_bitwise_not_twos_complement_identityUdf,
    int_bitwise_not_twos_complement_identityBuiltin, runExpr]

noncomputable def int_bitwise_not_twos_complement_identity :
    UdfPair Int Int where
  builtin := int_bitwise_not_twos_complement_identityBuiltin
  udf := int_bitwise_not_twos_complement_identityUdf
  funcEq := int_bitwise_not_twos_complement_identity_funcEq

theorem int_bitwise_not_twos_complement_identity_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              int_bitwise_not_twos_complement_identityBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              int_bitwise_not_twos_complement_identityUdf))
          Pipeline.nil +++ post)
      input :=
  int_bitwise_not_twos_complement_identity.rewriteWithColumnUpdate
    col_name pre post input

theorem int_bitwise_not_twos_complement_identity_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              int_bitwise_not_twos_complement_identityBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              int_bitwise_not_twos_complement_identityUdf))
          Pipeline.nil +++ post)
      input :=
  int_bitwise_not_twos_complement_identity.rewriteWithColumnAdd
    in_name out_name pre post input

theorem int_bitwise_not_twos_complement_identity_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline (DataKind.flat [{ name := out_name, type := Int }]).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                int_bitwise_not_twos_complement_identityBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                int_bitwise_not_twos_complement_identityUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  int_bitwise_not_twos_complement_identity.rewriteSelect
    in_name out_name pre post input

theorem int_bitwise_not_twos_complement_identity_orderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name Int]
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
                int_bitwise_not_twos_complement_identityBuiltin)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                int_bitwise_not_twos_complement_identityUdf)
              ascending])
          Pipeline.nil +++ post)
      input :=
  int_bitwise_not_twos_complement_identity.rewriteOrderBy
    in_name ascending pre post input

theorem int_bitwise_not_twos_complement_identity_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    [DecidableEq (Row [{ name := out_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.grouped [{ name := out_name, type := Int }] RowSchema).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                int_bitwise_not_twos_complement_identityBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                int_bitwise_not_twos_complement_identityUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  int_bitwise_not_twos_complement_identity.rewriteGroupBy
    in_name out_name pre post input

theorem int_bitwise_not_twos_complement_identity_dropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name Int]
    [DecidableEq (Row [{ name := key_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                int_bitwise_not_twos_complement_identityBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                int_bitwise_not_twos_complement_identityUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  int_bitwise_not_twos_complement_identity.rewriteDropDuplicates
    in_name key_name pre post input

end LeanDBProof
