import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_repeat_pmod6_by_python_multiplyBuiltin :
    Expr (String × ℤ) String :=
  Expr.repeat Expr.fst (Expr.mod Expr.snd (Expr.lit (6 : ℤ)))

noncomputable def string_repeat_pmod6_by_python_multiplyUdf :
    Expr (String × ℤ) String :=
  Expr.udf "string_repeat_pmod6_by_python_multiply"
    (fun p : String × ℤ =>
      some ("".intercalate (List.replicate (p.2 % 6).toNat p.1)))

theorem string_repeat_pmod6_by_python_multiply_funcEq :
    ∀ p,
      runExpr string_repeat_pmod6_by_python_multiplyUdf p =
        runExpr string_repeat_pmod6_by_python_multiplyBuiltin p := by
  intro p
  rfl

noncomputable def string_repeat_pmod6_by_python_multiply :
    UdfPair2 String ℤ String where
  builtin := string_repeat_pmod6_by_python_multiplyBuiltin
  udf := string_repeat_pmod6_by_python_multiplyUdf
  funcEq := string_repeat_pmod6_by_python_multiply_funcEq

theorem string_repeat_pmod6_by_python_multiply_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
    (target_name in_name1 in_name2 : ColName)
    [finder : FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 ℤ]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat (Schema.replaceAt FindCol.proof String)).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.withColumnUpdate target_name
                (((Expr.byName in_name1).pair
                    (Expr.byName in_name2)).compose
                  string_repeat_pmod6_by_python_multiply.builtin))
              Pipeline.nil +++
            post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.withColumnUpdate target_name
                (((Expr.byName in_name1).pair
                    (Expr.byName in_name2)).compose
                  string_repeat_pmod6_by_python_multiply.udf))
              Pipeline.nil +++
            post)
        input :=
  string_repeat_pmod6_by_python_multiply.rewriteWithColumnUpdate
    target_name in_name1 in_name2 pre post input

theorem string_repeat_pmod6_by_python_multiply_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 ℤ]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat
          (RowSchema ⊕ [{ name := out_name, type := String }])).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.withColumnAdd out_name
                (((Expr.byName in_name1).pair
                    (Expr.byName in_name2)).compose
                  string_repeat_pmod6_by_python_multiply.builtin))
              Pipeline.nil +++
            post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.withColumnAdd out_name
                (((Expr.byName in_name1).pair
                    (Expr.byName in_name2)).compose
                  string_repeat_pmod6_by_python_multiply.udf))
              Pipeline.nil +++
            post)
        input :=
  string_repeat_pmod6_by_python_multiply.rewriteWithColumnAdd
    in_name1 in_name2 out_name pre post input

theorem string_repeat_pmod6_by_python_multiply_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 ℤ]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline (DataKind.flat [{ name := out_name, type := String }]).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.select
                (Expr.consRow out_name
                  (((Expr.byName in_name1).pair
                    (Expr.byName in_name2)).compose
                    string_repeat_pmod6_by_python_multiply.builtin)
                  Expr.nilRow))
              Pipeline.nil +++
            post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.select
                (Expr.consRow out_name
                  (((Expr.byName in_name1).pair
                    (Expr.byName in_name2)).compose
                    string_repeat_pmod6_by_python_multiply.udf)
                  Expr.nilRow))
              Pipeline.nil +++
            post)
        input :=
  string_repeat_pmod6_by_python_multiply.rewriteSelect
    in_name1 in_name2 out_name pre post input

theorem string_repeat_pmod6_by_python_multiply_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 ℤ]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.orderBy
                [SortKey.byExpr
                  (((Expr.byName in_name1).pair
                    (Expr.byName in_name2)).compose
                    string_repeat_pmod6_by_python_multiply.builtin)
                  ascending])
              Pipeline.nil +++
            post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.orderBy
                [SortKey.byExpr
                  (((Expr.byName in_name1).pair
                    (Expr.byName in_name2)).compose
                    string_repeat_pmod6_by_python_multiply.udf)
                  ascending])
              Pipeline.nil +++
            post)
        input :=
  string_repeat_pmod6_by_python_multiply.rewriteOrderBy
    in_name1 in_name2 ascending pre post input

theorem string_repeat_pmod6_by_python_multiply_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 ℤ]
    [DecidableEq (Row [{ name := out_name, type := String }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.grouped [{ name := out_name, type := String }] RowSchema).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.groupBy
                (Expr.consRow out_name
                  (((Expr.byName in_name1).pair
                    (Expr.byName in_name2)).compose
                    string_repeat_pmod6_by_python_multiply.builtin)
                  Expr.nilRow))
              Pipeline.nil +++
            post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.groupBy
                (Expr.consRow out_name
                  (((Expr.byName in_name1).pair
                    (Expr.byName in_name2)).compose
                    string_repeat_pmod6_by_python_multiply.udf)
                  Expr.nilRow))
              Pipeline.nil +++
            post)
        input :=
  string_repeat_pmod6_by_python_multiply.rewriteGroupBy
    in_name1 in_name2 out_name pre post input

theorem string_repeat_pmod6_by_python_multiply_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 key_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 ℤ]
    [DecidableEq (Row [{ name := key_name, type := String }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.dropDuplicates
                (Expr.consRow key_name
                  (((Expr.byName in_name1).pair
                    (Expr.byName in_name2)).compose
                    string_repeat_pmod6_by_python_multiply.builtin)
                  Expr.nilRow))
              Pipeline.nil +++
            post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.dropDuplicates
                (Expr.consRow key_name
                  (((Expr.byName in_name1).pair
                    (Expr.byName in_name2)).compose
                    string_repeat_pmod6_by_python_multiply.udf)
                  Expr.nilRow))
              Pipeline.nil +++
            post)
        input :=
  string_repeat_pmod6_by_python_multiply.rewriteDropDuplicates
    in_name1 in_name2 key_name pre post input
