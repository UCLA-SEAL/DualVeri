import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

noncomputable def int_low_byte_bit_countBuiltin : Expr Int Int :=
  (Expr.mod (Expr.id : Expr Int Int) (Expr.lit 256 : Expr Int Int)).compose
    Expr.bitCount

noncomputable def int_low_byte_bit_countUdf : Expr Int Int :=
  Expr.udf "int_low_byte_bit_count" fun x =>
    some (Int.ofNat (Nat.popCount (Int.toNat (x % 256))))

theorem int_low_byte_bit_count_funcEq : ∀ x,
    runExpr int_low_byte_bit_countUdf x =
      runExpr int_low_byte_bit_countBuiltin x := by
  intro x
  rfl

noncomputable def int_low_byte_bit_count : UdfPair Int Int where
  builtin := int_low_byte_bit_countBuiltin
  udf := int_low_byte_bit_countUdf
  funcEq := int_low_byte_bit_count_funcEq

theorem int_low_byte_bit_count_rewriteWithColumnUpdate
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
            ((Expr.byName col_name).compose int_low_byte_bit_countBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose int_low_byte_bit_countUdf))
          Pipeline.nil +++
        post)
      input :=
  int_low_byte_bit_count.rewriteWithColumnUpdate col_name pre post input

theorem int_low_byte_bit_count_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat
          (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose int_low_byte_bit_countBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose int_low_byte_bit_countUdf))
          Pipeline.nil +++
        post)
      input :=
  int_low_byte_bit_count.rewriteWithColumnAdd in_name out_name pre post input

theorem int_low_byte_bit_count_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat [{ name := out_name, type := Int }]).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose int_low_byte_bit_countBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose int_low_byte_bit_countUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  int_low_byte_bit_count.rewriteSelect in_name out_name pre post input

theorem int_low_byte_bit_count_rewriteOrderBy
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
              ((Expr.byName in_name).compose int_low_byte_bit_countBuiltin)
              ascending])
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose int_low_byte_bit_countUdf)
              ascending])
          Pipeline.nil +++
        post)
      input :=
  int_low_byte_bit_count.rewriteOrderBy in_name ascending pre post input

theorem int_low_byte_bit_count_rewriteGroupBy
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
              ((Expr.byName in_name).compose int_low_byte_bit_countBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose int_low_byte_bit_countUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  int_low_byte_bit_count.rewriteGroupBy in_name out_name pre post input

theorem int_low_byte_bit_count_rewriteDropDuplicates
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
              ((Expr.byName in_name).compose int_low_byte_bit_countBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose int_low_byte_bit_countUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  int_low_byte_bit_count.rewriteDropDuplicates in_name key_name pre post input

end LeanDBProof
