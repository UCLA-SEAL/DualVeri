import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def int_pmod65536_hex_by_convBuiltin : Expr Int String :=
  (Expr.conv ((Expr.mod Expr.id (Expr.lit (65536 : Int))).compose Expr.cast)
    10 16).compose Expr.lower

def int_pmod65536_hex_by_convUdf : Expr Int String :=
  Expr.udf "int_pmod65536_hex_by_conv" fun x =>
    some ((String.conv (toString (x % 65536)) 10 16).toLower)

theorem int_pmod65536_hex_by_conv_funcEq : ∀ x,
    runExpr int_pmod65536_hex_by_convUdf x =
      runExpr int_pmod65536_hex_by_convBuiltin x := by
  intro x
  unfold int_pmod65536_hex_by_convUdf
  unfold int_pmod65536_hex_by_convBuiltin
  simp [runExpr, Castable.cast]

noncomputable def int_pmod65536_hex_by_conv : UdfPair Int String where
  builtin := int_pmod65536_hex_by_convBuiltin
  udf := int_pmod65536_hex_by_convUdf
  funcEq := int_pmod65536_hex_by_conv_funcEq

theorem int_pmod65536_hex_by_conv_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof String)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              int_pmod65536_hex_by_convBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              int_pmod65536_hex_by_convUdf))
          Pipeline.nil +++
        post)
      input := by
  exact int_pmod65536_hex_by_conv.rewriteWithColumnUpdate
    col_name pre post input

theorem int_pmod65536_hex_by_conv_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := String }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              int_pmod65536_hex_by_convBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              int_pmod65536_hex_by_convUdf))
          Pipeline.nil +++
        post)
      input := by
  exact int_pmod65536_hex_by_conv.rewriteWithColumnAdd
    in_name out_name pre post input

theorem int_pmod65536_hex_by_conv_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [{ name := out_name, type := String }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                int_pmod65536_hex_by_convBuiltin)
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
                int_pmod65536_hex_by_convUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_pmod65536_hex_by_conv.rewriteSelect
    in_name out_name pre post input

theorem int_pmod65536_hex_by_conv_rewriteOrderBy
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
                int_pmod65536_hex_by_convBuiltin)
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
                int_pmod65536_hex_by_convUdf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact int_pmod65536_hex_by_conv.rewriteOrderBy
    in_name ascending pre post input

theorem int_pmod65536_hex_by_conv_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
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
              ((Expr.byName in_name).compose
                int_pmod65536_hex_by_convBuiltin)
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
                int_pmod65536_hex_by_convUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_pmod65536_hex_by_conv.rewriteGroupBy
    in_name out_name pre post input

theorem int_pmod65536_hex_by_conv_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name Int]
    [DecidableEq (Row [{ name := key_name, type := String }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                int_pmod65536_hex_by_convBuiltin)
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
                int_pmod65536_hex_by_convUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_pmod65536_hex_by_conv.rewriteDropDuplicates
    in_name key_name pre post input
