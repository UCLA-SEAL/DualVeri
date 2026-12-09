import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

def string_array_repeat_join_null_elementBuiltin : Expr (String × ℤ) String :=
  Expr.arrayJoin
    (Expr.arrayRepeat
      (Expr.fst : Expr (String × ℤ) String)
      (Expr.mod (Expr.snd : Expr (String × ℤ) ℤ) (Expr.lit (5 : ℤ))))
    "|"
    (some "<NULL>")

def string_array_repeat_join_null_elementFun
    (x : String × ℤ) : Option String :=
  some
    (String.intercalate "|"
      (List.replicate (Int.toNat (x.2 % 5)) x.1))

def string_array_repeat_join_null_elementUdf : Expr (String × ℤ) String :=
  Expr.udf
    "string_array_repeat_join_null_element"
    string_array_repeat_join_null_elementFun

theorem string_array_repeat_join_null_element_funcEq :
    ∀ x,
      runExpr string_array_repeat_join_null_elementUdf x =
        runExpr string_array_repeat_join_null_elementBuiltin x := by
  intro x
  cases x with
  | mk s n =>
      unfold string_array_repeat_join_null_elementUdf
      unfold string_array_repeat_join_null_elementBuiltin
      unfold string_array_repeat_join_null_elementFun
      simp [runExpr]

def string_array_repeat_join_null_element : UdfPair2 String ℤ String where
  builtin := string_array_repeat_join_null_elementBuiltin
  udf := string_array_repeat_join_null_elementUdf
  funcEq := string_array_repeat_join_null_element_funcEq

theorem string_array_repeat_join_null_element_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
    (target_name in_name1 in_name2 : ColName)
    [FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 ℤ]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof String)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_array_repeat_join_null_elementBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_array_repeat_join_null_elementUdf))
          Pipeline.nil +++
        post)
      input :=
  string_array_repeat_join_null_element.rewriteWithColumnUpdate
    target_name in_name1 in_name2 pre post input

theorem string_array_repeat_join_null_element_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 ℤ]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := String }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_array_repeat_join_null_elementBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_array_repeat_join_null_elementUdf))
          Pipeline.nil +++
        post)
      input :=
  string_array_repeat_join_null_element.rewriteWithColumnAdd
    in_name1 in_name2 out_name pre post input

theorem string_array_repeat_join_null_element_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 ℤ]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [{ name := out_name, type := String }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_array_repeat_join_null_elementBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_array_repeat_join_null_elementUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  string_array_repeat_join_null_element.rewriteSelect
    in_name1 in_name2 out_name pre post input

theorem string_array_repeat_join_null_element_rewriteOrderBy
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
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_array_repeat_join_null_elementBuiltin)
              ascending])
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_array_repeat_join_null_elementUdf)
              ascending])
          Pipeline.nil +++
        post)
      input :=
  string_array_repeat_join_null_element.rewriteOrderBy
    in_name1 in_name2 ascending pre post input

theorem string_array_repeat_join_null_element_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 ℤ]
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
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_array_repeat_join_null_elementBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_array_repeat_join_null_elementUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  string_array_repeat_join_null_element.rewriteGroupBy
    in_name1 in_name2 out_name pre post input

theorem string_array_repeat_join_null_element_rewriteDropDuplicates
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
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_array_repeat_join_null_elementBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_array_repeat_join_null_elementUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  string_array_repeat_join_null_element.rewriteDropDuplicates
    in_name1 in_name2 key_name pre post input
