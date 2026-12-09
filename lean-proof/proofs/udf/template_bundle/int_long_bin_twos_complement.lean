import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def int_long_bin_twos_complementBuiltin : Expr Int String :=
  Expr.when
    (Expr.ge Expr.id (Expr.lit (0 : Int)))
    Expr.bin
    ((Expr.add Expr.id (Expr.lit ((2 : Int) ^ 64))).compose Expr.bin)

noncomputable def int_long_bin_twos_complementUdf : Expr Int String :=
  Expr.udf "int_long_bin_twos_complement" fun x : Int =>
    some (if x >= 0 then
      String.ofList (Nat.toDigits 2 x.toNat)
    else
      String.ofList (Nat.toDigits 2 (x + (2 : Int) ^ 64).toNat))

theorem int_long_bin_twos_complement_funcEq :
    ∀ x, runExpr int_long_bin_twos_complementUdf x =
      runExpr int_long_bin_twos_complementBuiltin x := by
  intro x
  unfold int_long_bin_twos_complementUdf
  unfold int_long_bin_twos_complementBuiltin
  by_cases hx : 0 ≤ x
  · have hc : compare x 0 = Ordering.gt ∨ x = 0 := by
      by_cases hz : x = 0
      · exact Or.inr hz
      · exact Or.inl (Int.compare_eq_gt.mpr (by omega))
    simp [runExpr.eq_def, hx, hc]
  · have hc : ¬ (compare x 0 = Ordering.gt ∨ x = 0) := by
      intro h
      cases h with
      | inl hgt =>
          have hlt : 0 < x := Int.compare_eq_gt.mp hgt
          omega
      | inr hz => omega
    simp [runExpr.eq_def, hx, hc]

noncomputable def int_long_bin_twos_complement : UdfPair Int String where
  builtin := int_long_bin_twos_complementBuiltin
  udf := int_long_bin_twos_complementUdf
  funcEq := int_long_bin_twos_complement_funcEq

theorem int_long_bin_twos_complement_rewriteWithColumnUpdate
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
              int_long_bin_twos_complementBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose int_long_bin_twos_complementUdf))
          Pipeline.nil +++ post)
      input :=
  int_long_bin_twos_complement.rewriteWithColumnUpdate
    col_name pre post input

theorem int_long_bin_twos_complement_rewriteWithColumnAdd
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
              int_long_bin_twos_complementBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose int_long_bin_twos_complementUdf))
          Pipeline.nil +++ post)
      input :=
  int_long_bin_twos_complement.rewriteWithColumnAdd
    in_name out_name pre post input

theorem int_long_bin_twos_complement_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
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
                int_long_bin_twos_complementBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose int_long_bin_twos_complementUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  int_long_bin_twos_complement.rewriteSelect in_name out_name pre post input

theorem int_long_bin_twos_complement_rewriteOrderBy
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
                int_long_bin_twos_complementBuiltin)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose int_long_bin_twos_complementUdf)
              ascending])
          Pipeline.nil +++ post)
      input :=
  int_long_bin_twos_complement.rewriteOrderBy
    in_name ascending pre post input

theorem int_long_bin_twos_complement_rewriteGroupBy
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
                int_long_bin_twos_complementBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose int_long_bin_twos_complementUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  int_long_bin_twos_complement.rewriteGroupBy in_name out_name pre post input

theorem int_long_bin_twos_complement_rewriteDropDuplicates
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
                int_long_bin_twos_complementBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose int_long_bin_twos_complementUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  int_long_bin_twos_complement.rewriteDropDuplicates
    in_name key_name pre post input
