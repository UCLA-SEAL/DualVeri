import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

def string_ascii_encode_replace_round_tripBuiltin : Expr String String :=
  (Expr.cast : Expr String ByteArray).compose
    (Expr.cast : Expr ByteArray String)

def string_ascii_encode_replace_round_tripUdf : Expr String String :=
  Expr.udf "string_ascii_encode_replace_round_trip" fun x =>
    some ((String.fromUTF8? x.toByteArray).getD "")

theorem string_ascii_encode_replace_round_trip_funcEq :
    ∀ x, runExpr string_ascii_encode_replace_round_tripUdf x =
      runExpr string_ascii_encode_replace_round_tripBuiltin x := by
  intro x
  rfl

def string_ascii_encode_replace_round_trip : UdfPair String String where
  builtin := string_ascii_encode_replace_round_tripBuiltin
  udf := string_ascii_encode_replace_round_tripUdf
  funcEq := string_ascii_encode_replace_round_trip_funcEq

theorem string_ascii_encode_replace_round_trip_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [inst : FindCol RowSchema col_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (Schema.replaceAt
          (@FindCol.proof RowSchema col_name String inst) String)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              string_ascii_encode_replace_round_tripBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              string_ascii_encode_replace_round_tripUdf))
          Pipeline.nil +++ post)
      input :=
  string_ascii_encode_replace_round_trip.rewriteWithColumnUpdate col_name
    pre post input

theorem string_ascii_encode_replace_round_trip_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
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
              string_ascii_encode_replace_round_tripBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              string_ascii_encode_replace_round_tripUdf))
          Pipeline.nil +++ post)
      input :=
  string_ascii_encode_replace_round_trip.rewriteWithColumnAdd in_name out_name
    pre post input

theorem string_ascii_encode_replace_round_trip_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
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
              ((Expr.byName in_name).compose
                string_ascii_encode_replace_round_tripBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_ascii_encode_replace_round_tripUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  string_ascii_encode_replace_round_trip.rewriteSelect in_name out_name
    pre post input

theorem string_ascii_encode_replace_round_trip_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name String]
    [Ord String]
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
                string_ascii_encode_replace_round_tripBuiltin)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                string_ascii_encode_replace_round_tripUdf)
              ascending])
          Pipeline.nil +++ post)
      input :=
  string_ascii_encode_replace_round_trip.rewriteOrderBy in_name ascending
    pre post input

theorem string_ascii_encode_replace_round_trip_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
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
                string_ascii_encode_replace_round_tripBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_ascii_encode_replace_round_tripUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  string_ascii_encode_replace_round_trip.rewriteGroupBy in_name out_name
    pre post input

theorem string_ascii_encode_replace_round_trip_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name String]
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
                string_ascii_encode_replace_round_tripBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                string_ascii_encode_replace_round_tripUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  string_ascii_encode_replace_round_trip.rewriteDropDuplicates in_name key_name
    pre post input

end LeanDBProof
