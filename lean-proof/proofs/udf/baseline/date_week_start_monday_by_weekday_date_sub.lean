import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline
import LeanDBProof.Domain

open LeanDBProof

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.flexible false

noncomputable def date_week_start_monday_by_weekday_date_subBuiltin :
    Expr Std.Time.PlainDate Std.Time.PlainDate :=
  Expr.dateSub Expr.id (Expr.compose Expr.id Expr.weekDay)

noncomputable def date_week_start_monday_by_weekday_date_subUdf :
    Expr Std.Time.PlainDate Std.Time.PlainDate :=
  Expr.udf "date_week_start_monday_by_weekday_date_sub" fun x =>
    some (Std.Time.PlainDate.subDaysInt x (Std.Time.PlainDate.sparkWeekday x))

theorem date_week_start_monday_by_weekday_date_sub_funcEq
    (x : Std.Time.PlainDate) :
    runExpr date_week_start_monday_by_weekday_date_subBuiltin x =
      runExpr date_week_start_monday_by_weekday_date_subUdf x := by
  unfold date_week_start_monday_by_weekday_date_subBuiltin
  unfold date_week_start_monday_by_weekday_date_subUdf
  simp [runExpr]

noncomputable def date_week_start_monday_by_weekday_date_subBuiltinOnCol
    {RowSchema : Schema} {name : ColName}
    (colRef : ColumnRef RowSchema name Std.Time.PlainDate) :
    Expr (Row RowSchema) Std.Time.PlainDate :=
  Expr.compose (Expr.col colRef)
    date_week_start_monday_by_weekday_date_subBuiltin

noncomputable def date_week_start_monday_by_weekday_date_subUdfOnCol
    {RowSchema : Schema} {name : ColName}
    (colRef : ColumnRef RowSchema name Std.Time.PlainDate) :
    Expr (Row RowSchema) Std.Time.PlainDate :=
  Expr.compose (Expr.col colRef)
    date_week_start_monday_by_weekday_date_subUdf

theorem date_week_start_monday_by_weekday_date_sub_colEq
    {RowSchema : Schema} {name : ColName}
    (colRef : ColumnRef RowSchema name Std.Time.PlainDate)
    (row : Row RowSchema) :
    runExpr (date_week_start_monday_by_weekday_date_subBuiltinOnCol colRef)
        row =
      runExpr (date_week_start_monday_by_weekday_date_subUdfOnCol colRef)
        row := by
  unfold date_week_start_monday_by_weekday_date_subBuiltinOnCol
  unfold date_week_start_monday_by_weekday_date_subUdfOnCol
  simp only [runExpr]
  cases h : Row.getCol colRef row with
  | none => simp [h]
  | some x =>
      simp [h, date_week_start_monday_by_weekday_date_sub_funcEq x]

noncomputable def date_week_start_monday_by_weekday_date_subBuiltinRow
    {RowSchema : Schema} {name : ColName}
    (outName : ColName)
    (colRef : ColumnRef RowSchema name Std.Time.PlainDate) :
    Expr (Row RowSchema) (Row [{ name := outName, type := Std.Time.PlainDate }]) :=
  Expr.consRow outName
    (date_week_start_monday_by_weekday_date_subBuiltinOnCol colRef)
    Expr.nilRow

noncomputable def date_week_start_monday_by_weekday_date_subUdfRow
    {RowSchema : Schema} {name : ColName}
    (outName : ColName)
    (colRef : ColumnRef RowSchema name Std.Time.PlainDate) :
    Expr (Row RowSchema) (Row [{ name := outName, type := Std.Time.PlainDate }]) :=
  Expr.consRow outName
    (date_week_start_monday_by_weekday_date_subUdfOnCol colRef)
    Expr.nilRow

theorem date_week_start_monday_by_weekday_date_sub_rowEq
    {RowSchema : Schema} {name : ColName} (outName : ColName)
    (colRef : ColumnRef RowSchema name Std.Time.PlainDate)
    (row : Row RowSchema) :
    runExpr (date_week_start_monday_by_weekday_date_subBuiltinRow
        outName colRef) row =
      runExpr (date_week_start_monday_by_weekday_date_subUdfRow
        outName colRef) row := by
  unfold date_week_start_monday_by_weekday_date_subBuiltinRow
  unfold date_week_start_monday_by_weekday_date_subUdfRow
  simp [runExpr, date_week_start_monday_by_weekday_date_sub_colEq colRef row]

theorem pipeline_swap_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    {op opAlt : DFOp InputKind OutputKind}
    (opEq : op ≈ opAlt) (input : In) :
    runPipeline ((pre +++ Pipeline.consOp op Pipeline.nil) +++ post)
        input =
      runPipeline ((pre +++ Pipeline.consOp opAlt Pipeline.nil) +++ post)
        input := by
  simp only [runPipeline_append, runPipeline]
  exact congrArg (runPipeline post) (opEq (runPipeline pre input))

theorem date_week_start_monday_by_weekday_date_sub_withColumnUpdate
    {In Out : Type} {RowSchema : Schema} {name : ColName}
    (target : ColName)
    [finder : FindCol RowSchema target Std.Time.PlainDate]
    (colRef : ColumnRef RowSchema name Std.Time.PlainDate)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof Std.Time.PlainDate)).toType
      Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target
          (date_week_start_monday_by_weekday_date_subBuiltinOnCol colRef))
        Pipeline.nil) +++ post) input =
      runPipeline ((pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target
          (date_week_start_monday_by_weekday_date_subUdfOnCol colRef))
        Pipeline.nil) +++ post) input := by
  apply pipeline_swap_of_DFOp_equiv pre post
  exact DFOp_withColumnUpdate_equiv_of_funext target
    (date_week_start_monday_by_weekday_date_sub_colEq colRef)

theorem date_week_start_monday_by_weekday_date_sub_withColumnAdd
    {In Out : Type} {RowSchema : Schema} {name : ColName}
    (newName : ColName)
    (colRef : ColumnRef RowSchema name Std.Time.PlainDate)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (RowSchema ⊕ [{ name := newName, type := Std.Time.PlainDate }])).toType
      Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
        (DFOp.withColumnAdd newName
          (date_week_start_monday_by_weekday_date_subBuiltinOnCol colRef))
        Pipeline.nil) +++ post) input =
      runPipeline ((pre +++ Pipeline.consOp
        (DFOp.withColumnAdd newName
          (date_week_start_monday_by_weekday_date_subUdfOnCol colRef))
        Pipeline.nil) +++ post) input := by
  apply pipeline_swap_of_DFOp_equiv pre post
  exact DFOp_withColumnAdd_equiv_of_funext newName
    (date_week_start_monday_by_weekday_date_sub_colEq colRef)

theorem date_week_start_monday_by_weekday_date_sub_select
    {In Out : Type} {RowSchema : Schema} {name : ColName}
    (outName : ColName)
    (colRef : ColumnRef RowSchema name Std.Time.PlainDate)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := outName, type := Std.Time.PlainDate }]).toType
      Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
        (DFOp.select
          (date_week_start_monday_by_weekday_date_subBuiltinRow
            outName colRef))
        Pipeline.nil) +++ post) input =
      runPipeline ((pre +++ Pipeline.consOp
        (DFOp.select
          (date_week_start_monday_by_weekday_date_subUdfRow
            outName colRef))
        Pipeline.nil) +++ post) input := by
  apply pipeline_swap_of_DFOp_equiv pre post
  exact DFOp_select_equiv_of_funext
    (date_week_start_monday_by_weekday_date_sub_rowEq outName colRef)

theorem date_week_start_monday_by_weekday_date_sub_orderBy
    {In Out : Type} {RowSchema : Schema} {name : ColName}
    (colRef : ColumnRef RowSchema name Std.Time.PlainDate)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (date_week_start_monday_by_weekday_date_subBuiltinOnCol colRef)
            true])
        Pipeline.nil) +++ post) input =
      runPipeline ((pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (date_week_start_monday_by_weekday_date_subUdfOnCol colRef)
            true])
        Pipeline.nil) +++ post) input := by
  apply pipeline_swap_of_DFOp_equiv pre post
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr]
  rw [date_week_start_monday_by_weekday_date_sub_colEq colRef r1]
  rw [date_week_start_monday_by_weekday_date_sub_colEq colRef r2]

theorem date_week_start_monday_by_weekday_date_sub_groupBy
    {In Out : Type} {RowSchema : Schema} {name : ColName}
    (outName : ColName)
    (colRef : ColumnRef RowSchema name Std.Time.PlainDate)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped
        [{ name := outName, type := Std.Time.PlainDate }] RowSchema).toType
      Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
        (DFOp.groupBy
          (date_week_start_monday_by_weekday_date_subBuiltinRow
            outName colRef))
        Pipeline.nil) +++ post) input =
      runPipeline ((pre +++ Pipeline.consOp
        (DFOp.groupBy
          (date_week_start_monday_by_weekday_date_subUdfRow
            outName colRef))
        Pipeline.nil) +++ post) input := by
  apply pipeline_swap_of_DFOp_equiv pre post
  exact DFOp_groupBy_equiv_of_funext
    (date_week_start_monday_by_weekday_date_sub_rowEq outName colRef)

theorem date_week_start_monday_by_weekday_date_sub_dropDuplicates
    {In Out : Type} {RowSchema : Schema} {name : ColName}
    (outName : ColName)
    (colRef : ColumnRef RowSchema name Std.Time.PlainDate)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (date_week_start_monday_by_weekday_date_subBuiltinRow
            outName colRef))
        Pipeline.nil) +++ post) input =
      runPipeline ((pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (date_week_start_monday_by_weekday_date_subUdfRow
            outName colRef))
        Pipeline.nil) +++ post) input := by
  apply pipeline_swap_of_DFOp_equiv pre post
  exact DFOp_dropDuplicates_equiv_of_funext
    (date_week_start_monday_by_weekday_date_sub_rowEq outName colRef)
