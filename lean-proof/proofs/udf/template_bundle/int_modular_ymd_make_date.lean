import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

noncomputable def int_modular_ymd_make_dateBuiltin :
    Expr (Int × Int × Int) Std.Time.PlainDate :=
  Expr.makeDate
    (Expr.add (Expr.lit (2000 : Int)) (Expr.mod Expr.fst (Expr.lit (50 : Int))))
    (Expr.add (Expr.lit (1 : Int))
      (Expr.mod (Expr.compose Expr.snd Expr.fst) (Expr.lit (12 : Int))))
    (Expr.add (Expr.lit (1 : Int))
      (Expr.mod (Expr.compose Expr.snd Expr.snd) (Expr.lit (28 : Int))))

noncomputable def int_modular_ymd_make_dateUdf :
    Expr (Int × Int × Int) Std.Time.PlainDate :=
  Expr.udf "int_modular_ymd_make_date" (fun p =>
    Std.Time.PlainDate.ofInts
      (2000 + (p.1 % 50))
      (1 + (p.2.1 % 12))
      (1 + (p.2.2 % 28)))

theorem int_modular_ymd_make_date_funcEq :
    ∀ x, runExpr int_modular_ymd_make_dateUdf x =
      runExpr int_modular_ymd_make_dateBuiltin x := by
  intro x
  rfl

noncomputable def int_modular_ymd_make_date :
    UdfPair3 Int Int Int Std.Time.PlainDate where
  builtin := int_modular_ymd_make_dateBuiltin
  udf := int_modular_ymd_make_dateUdf
  funcEq := int_modular_ymd_make_date_funcEq

noncomputable def int_modular_ymd_make_dateCols
    {RowSchema : Schema} (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int] :
    Expr (Row RowSchema) (Int × Int × Int) :=
  (Expr.byName in_name1).pair
    ((Expr.byName in_name2).pair (Expr.byName in_name3))

theorem int_modular_ymd_make_date_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
    (target_name in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (Schema.replaceAt (FindCol.proof (name := target_name))
          Std.Time.PlainDate)).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            ((int_modular_ymd_make_dateCols
              (RowSchema := RowSchema) in_name1 in_name2 in_name3).compose
              int_modular_ymd_make_dateBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            ((int_modular_ymd_make_dateCols
              (RowSchema := RowSchema) in_name1 in_name2 in_name3).compose
              int_modular_ymd_make_dateUdf))
          Pipeline.nil +++ post)
      input := by
  exact int_modular_ymd_make_date.rewriteWithColumnUpdate
    target_name in_name1 in_name2 in_name3 pre post input

theorem int_modular_ymd_make_date_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (RowSchema ⊕ [{ name := out_name, type := Std.Time.PlainDate }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((int_modular_ymd_make_dateCols
              (RowSchema := RowSchema) in_name1 in_name2 in_name3).compose
              int_modular_ymd_make_dateBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((int_modular_ymd_make_dateCols
              (RowSchema := RowSchema) in_name1 in_name2 in_name3).compose
              int_modular_ymd_make_dateUdf))
          Pipeline.nil +++ post)
      input := by
  exact int_modular_ymd_make_date.rewriteWithColumnAdd
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_modular_ymd_make_date_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Std.Time.PlainDate }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((int_modular_ymd_make_dateCols
                (RowSchema := RowSchema) in_name1 in_name2 in_name3).compose
                int_modular_ymd_make_dateBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((int_modular_ymd_make_dateCols
                (RowSchema := RowSchema) in_name1 in_name2 in_name3).compose
                int_modular_ymd_make_dateUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact int_modular_ymd_make_date.rewriteSelect
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_modular_ymd_make_date_orderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [Ord Std.Time.PlainDate]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((int_modular_ymd_make_dateCols
                (RowSchema := RowSchema) in_name1 in_name2 in_name3).compose
                int_modular_ymd_make_dateBuiltin)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((int_modular_ymd_make_dateCols
                (RowSchema := RowSchema) in_name1 in_name2 in_name3).compose
                int_modular_ymd_make_dateUdf)
              ascending])
          Pipeline.nil +++ post)
      input := by
  exact int_modular_ymd_make_date.rewriteOrderBy
    in_name1 in_name2 in_name3 ascending pre post input

theorem int_modular_ymd_make_date_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [DecidableEq (Row [{ name := out_name, type := Std.Time.PlainDate }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Std.Time.PlainDate }]
        RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((int_modular_ymd_make_dateCols
                (RowSchema := RowSchema) in_name1 in_name2 in_name3).compose
                int_modular_ymd_make_dateBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((int_modular_ymd_make_dateCols
                (RowSchema := RowSchema) in_name1 in_name2 in_name3).compose
                int_modular_ymd_make_dateUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact int_modular_ymd_make_date.rewriteGroupBy
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_modular_ymd_make_date_dropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 key_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [DecidableEq (Row [{ name := key_name, type := Std.Time.PlainDate }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((int_modular_ymd_make_dateCols
                (RowSchema := RowSchema) in_name1 in_name2 in_name3).compose
                int_modular_ymd_make_dateBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((int_modular_ymd_make_dateCols
                (RowSchema := RowSchema) in_name1 in_name2 in_name3).compose
                int_modular_ymd_make_dateUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact int_modular_ymd_make_date.rewriteDropDuplicates
    in_name1 in_name2 in_name3 key_name pre post input

end LeanDBProof
