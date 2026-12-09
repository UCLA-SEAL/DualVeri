import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

noncomputable def int_null_select_string_by_nvl2Builtin :
    Expr (Option Int × String × String) String :=
  Expr.when
    ((Expr.fst : Expr (Option Int × String × String) (Option Int)).compose
      Expr.isNull)
    ((Expr.snd : Expr (Option Int × String × String) (String × String)).compose
      (Expr.snd : Expr (String × String) String))
    ((Expr.snd : Expr (Option Int × String × String) (String × String)).compose
      (Expr.fst : Expr (String × String) String))

def int_null_select_string_by_nvl2Udf :
    Expr (Option Int × String × String) String :=
  Expr.udf "int_null_select_string_by_nvl2" fun x =>
    match x.1 with
    | none => some x.2.2
    | some _ => some x.2.1

theorem int_null_select_string_by_nvl2_funcEq :
    ∀ x, runExpr int_null_select_string_by_nvl2Udf x =
      runExpr int_null_select_string_by_nvl2Builtin x := by
  intro x
  rcases x with ⟨x, y, z⟩
  cases x <;> rfl

noncomputable def int_null_select_string_by_nvl2 :
    UdfPair3 (Option Int) String String String where
  builtin := int_null_select_string_by_nvl2Builtin
  udf := int_null_select_string_by_nvl2Udf
  funcEq := int_null_select_string_by_nvl2_funcEq

theorem int_null_select_string_by_nvl2_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
    (target_name in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 (Option Int)]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof String)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_null_select_string_by_nvl2Builtin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_null_select_string_by_nvl2Udf))
          Pipeline.nil +++
        post)
      input :=
  int_null_select_string_by_nvl2.rewriteWithColumnUpdate
    target_name in_name1 in_name2 in_name3 pre post input

theorem int_null_select_string_by_nvl2_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 (Option Int)]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := String }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_null_select_string_by_nvl2Builtin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_null_select_string_by_nvl2Udf))
          Pipeline.nil +++
        post)
      input :=
  int_null_select_string_by_nvl2.rewriteWithColumnAdd
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_null_select_string_by_nvl2_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 (Option Int)]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := String }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_null_select_string_by_nvl2Builtin)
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
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_null_select_string_by_nvl2Udf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  int_null_select_string_by_nvl2.rewriteSelect
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_null_select_string_by_nvl2_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 (Option Int)]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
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
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_null_select_string_by_nvl2Builtin)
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
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_null_select_string_by_nvl2Udf)
              ascending])
          Pipeline.nil +++
        post)
      input :=
  int_null_select_string_by_nvl2.rewriteOrderBy
    in_name1 in_name2 in_name3 ascending pre post input

theorem int_null_select_string_by_nvl2_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 (Option Int)]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    [DecidableEq (Row [{ name := out_name, type := String }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := String }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_null_select_string_by_nvl2Builtin)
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
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_null_select_string_by_nvl2Udf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  int_null_select_string_by_nvl2.rewriteGroupBy
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_null_select_string_by_nvl2_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 key_name : ColName)
    [FindCol RowSchema in_name1 (Option Int)]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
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
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_null_select_string_by_nvl2Builtin)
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
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_null_select_string_by_nvl2Udf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  int_null_select_string_by_nvl2.rewriteDropDuplicates
    in_name1 in_name2 in_name3 key_name pre post input

end LeanDBProof
