import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

noncomputable def int_printable_ascii_chr_by_pmodBuiltin : Expr Int String :=
  Expr.compose
    (Expr.add
      (Expr.mod (Expr.id : Expr Int Int) (Expr.lit (95 : Int)))
      (Expr.lit (32 : Int)))
    Expr.chr

noncomputable def int_printable_ascii_chr_by_pmodUdf : Expr Int String :=
  Expr.udf "int_printable_ascii_chr_by_pmod"
    (fun x : Int =>
      some (String.singleton (Char.ofNat (((x % 95) + 32).toNat))))

theorem int_printable_ascii_chr_by_pmod_funcEq :
    ∀ x,
      runExpr int_printable_ascii_chr_by_pmodUdf x =
        runExpr int_printable_ascii_chr_by_pmodBuiltin x := by
  intro x
  simp [int_printable_ascii_chr_by_pmodUdf,
    int_printable_ascii_chr_by_pmodBuiltin, runExpr]
  congr 2
  omega

noncomputable def int_printable_ascii_chr_by_pmod : UdfPair Int String where
  builtin := int_printable_ascii_chr_by_pmodBuiltin
  udf := int_printable_ascii_chr_by_pmodUdf
  funcEq := int_printable_ascii_chr_by_pmod_funcEq

theorem int_printable_ascii_chr_by_pmod_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat (Schema.replaceAt FindCol.proof String)).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              int_printable_ascii_chr_by_pmodBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              int_printable_ascii_chr_by_pmodUdf))
          Pipeline.nil +++ post)
      input := by
  simpa [int_printable_ascii_chr_by_pmod] using
    int_printable_ascii_chr_by_pmod.rewriteWithColumnUpdate
      col_name pre post input

theorem int_printable_ascii_chr_by_pmod_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := String }])).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              int_printable_ascii_chr_by_pmodBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              int_printable_ascii_chr_by_pmodUdf))
          Pipeline.nil +++ post)
      input := by
  simpa [int_printable_ascii_chr_by_pmod] using
    int_printable_ascii_chr_by_pmod.rewriteWithColumnAdd
      in_name out_name pre post input

theorem int_printable_ascii_chr_by_pmod_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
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
              ((Expr.byName in_name).compose
                int_printable_ascii_chr_by_pmodBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                int_printable_ascii_chr_by_pmodUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  simpa [int_printable_ascii_chr_by_pmod] using
    int_printable_ascii_chr_by_pmod.rewriteSelect
      in_name out_name pre post input

theorem int_printable_ascii_chr_by_pmod_rewriteOrderBy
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
                int_printable_ascii_chr_by_pmodBuiltin)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                int_printable_ascii_chr_by_pmodUdf)
              ascending])
          Pipeline.nil +++ post)
      input := by
  simpa [int_printable_ascii_chr_by_pmod] using
    int_printable_ascii_chr_by_pmod.rewriteOrderBy
      in_name ascending pre post input

theorem int_printable_ascii_chr_by_pmod_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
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
              ((Expr.byName in_name).compose
                int_printable_ascii_chr_by_pmodBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                int_printable_ascii_chr_by_pmodUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  simpa [int_printable_ascii_chr_by_pmod] using
    int_printable_ascii_chr_by_pmod.rewriteGroupBy
      in_name out_name pre post input

theorem int_printable_ascii_chr_by_pmod_rewriteDropDuplicates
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
                int_printable_ascii_chr_by_pmodBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                int_printable_ascii_chr_by_pmodUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  simpa [int_printable_ascii_chr_by_pmod] using
    int_printable_ascii_chr_by_pmod.rewriteDropDuplicates
      in_name key_name pre post input

end LeanDBProof
