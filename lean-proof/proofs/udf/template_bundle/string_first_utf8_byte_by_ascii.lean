import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_first_utf8_byte_by_asciiBuiltin : Expr String Int :=
  Expr.ascii

def string_first_utf8_byte_by_asciiValue (x : String) : Option Int :=
  match x.toUTF8.toList with
  | [] => some 0
  | byte :: _ => some (Int.ofNat byte.toNat)

def string_first_utf8_byte_by_asciiUdf : Expr String Int :=
  Expr.udf "string_first_utf8_byte_by_ascii"
    string_first_utf8_byte_by_asciiValue

theorem string_first_utf8_byte_by_ascii_funcEq :
    ∀ x, runExpr string_first_utf8_byte_by_asciiUdf x =
      runExpr string_first_utf8_byte_by_asciiBuiltin x := by
  intro x
  unfold string_first_utf8_byte_by_asciiUdf
  unfold string_first_utf8_byte_by_asciiBuiltin
  unfold string_first_utf8_byte_by_asciiValue
  unfold runExpr
  cases h : x.toByteArray.toList with
  | nil => simp [String.toUTF8, h]
  | cons byte bytes => simp [String.toUTF8, h]

noncomputable def string_first_utf8_byte_by_ascii : UdfPair String Int where
  builtin := string_first_utf8_byte_by_asciiBuiltin
  udf := string_first_utf8_byte_by_asciiUdf
  funcEq := string_first_utf8_byte_by_ascii_funcEq

theorem string_first_utf8_byte_by_ascii_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name String]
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
              string_first_utf8_byte_by_asciiBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              string_first_utf8_byte_by_asciiUdf))
          Pipeline.nil +++
        post)
      input := by
  exact string_first_utf8_byte_by_ascii.rewriteWithColumnUpdate
    col_name pre post input

theorem string_first_utf8_byte_by_ascii_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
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
            ((Expr.byName in_name).compose
              string_first_utf8_byte_by_asciiBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              string_first_utf8_byte_by_asciiUdf))
          Pipeline.nil +++
        post)
      input := by
  exact string_first_utf8_byte_by_ascii.rewriteWithColumnAdd
    in_name out_name pre post input

theorem string_first_utf8_byte_by_ascii_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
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
              ((Expr.byName in_name).compose
                string_first_utf8_byte_by_asciiBuiltin)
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
                string_first_utf8_byte_by_asciiUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_first_utf8_byte_by_ascii.rewriteSelect
    in_name out_name pre post input

theorem string_first_utf8_byte_by_ascii_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name String] [Ord Int]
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
                string_first_utf8_byte_by_asciiBuiltin)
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
                string_first_utf8_byte_by_asciiUdf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact string_first_utf8_byte_by_ascii.rewriteOrderBy
    in_name ascending pre post input

theorem string_first_utf8_byte_by_ascii_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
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
                string_first_utf8_byte_by_asciiBuiltin)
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
                string_first_utf8_byte_by_asciiUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_first_utf8_byte_by_ascii.rewriteGroupBy
    in_name out_name pre post input

theorem string_first_utf8_byte_by_ascii_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name String]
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
                string_first_utf8_byte_by_asciiBuiltin)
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
                string_first_utf8_byte_by_asciiUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_first_utf8_byte_by_ascii.rewriteDropDuplicates
    in_name key_name pre post input
