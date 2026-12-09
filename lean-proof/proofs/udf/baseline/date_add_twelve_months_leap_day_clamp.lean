import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof
open Std.Time

noncomputable def date_add_twelve_months_leap_day_clampBuiltin :
    Expr PlainDate PlainDate :=
  Expr.when (Expr.le Expr.year (Expr.lit (9998 : Int)))
    (Expr.addMonths Expr.id (Expr.lit (12 : Int)))
    Expr.null

noncomputable def date_add_twelve_months_leap_day_clampUdf :
    Expr PlainDate PlainDate :=
  Expr.udf "date_add_twelve_months_leap_day_clamp" fun d =>
    if compare d.year.toInt (9998 : Int) == Ordering.lt ||
        compare d.year.toInt (9998 : Int) == Ordering.eq then
      some (d.addMonthsSpark 12)
    else
      none

theorem date_add_twelve_months_leap_day_clamp_funcEq
    (d : PlainDate) :
    runExpr date_add_twelve_months_leap_day_clampBuiltin d =
      runExpr date_add_twelve_months_leap_day_clampUdf d := by
  simp [date_add_twelve_months_leap_day_clampBuiltin,
    date_add_twelve_months_leap_day_clampUdf, runExpr]

theorem date_add_twelve_months_leap_day_clamp_composeFuncEq
    {α γ : Type} (source : Expr α PlainDate) (k : Expr PlainDate γ)
    (x : α) :
    runExpr
        ((source.compose date_add_twelve_months_leap_day_clampBuiltin).compose k) x =
      runExpr
        ((source.compose date_add_twelve_months_leap_day_clampUdf).compose k) x := by
  simp only [runExpr]
  cases runExpr source x with
  | none => simp
  | some d => simp [date_add_twelve_months_leap_day_clamp_funcEq d]

theorem date_add_twelve_months_leap_day_clamp_rowFuncEq
    {RowSchema : Schema} (source : Expr (Row RowSchema) PlainDate)
    (row : Row RowSchema) :
    runExpr (source.compose date_add_twelve_months_leap_day_clampBuiltin) row =
      runExpr (source.compose date_add_twelve_months_leap_day_clampUdf) row := by
  simp only [runExpr]
  cases runExpr source row with
  | none => simp
  | some d => simp [date_add_twelve_months_leap_day_clamp_funcEq d]

theorem date_add_twelve_months_leap_day_clamp_withColumnUpdate
    {RowSchema : Schema} {name : ColName}
    [finder : FindCol RowSchema name PlainDate]
    {In Out : Type}
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database (Schema.replaceAt finder.proof PlainDate)) Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate (finder := finder) name
        ((Expr.col finder.proof).compose
          date_add_twelve_months_leap_day_clampBuiltin))
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate (finder := finder) name
        ((Expr.col finder.proof).compose
          date_add_twelve_months_leap_day_clampUdf))
      Pipeline.nil) +++ post) input := by
  simp only [runPipeline_append]
  apply congrArg (runPipeline post)
  simp [runPipeline]
  apply DFOp_withColumnUpdate_equiv_of_funext
  intro row
  exact date_add_twelve_months_leap_day_clamp_rowFuncEq (Expr.col finder.proof) row

theorem date_add_twelve_months_leap_day_clamp_withColumnAdd
    {RowSchema : Schema} {sourceName newName : ColName}
    [finder : FindCol RowSchema sourceName PlainDate]
    {In Out : Type}
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database (RowSchema ⊕ [⟨newName, PlainDate⟩])) Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.withColumnAdd newName
        ((Expr.col finder.proof).compose
          date_add_twelve_months_leap_day_clampBuiltin))
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.withColumnAdd newName
        ((Expr.col finder.proof).compose
          date_add_twelve_months_leap_day_clampUdf))
      Pipeline.nil) +++ post) input := by
  simp only [runPipeline_append]
  apply congrArg (runPipeline post)
  simp [runPipeline]
  apply DFOp_withColumnAdd_equiv_of_funext
  intro row
  exact date_add_twelve_months_leap_day_clamp_rowFuncEq (Expr.col finder.proof) row

theorem date_add_twelve_months_leap_day_clamp_select
    {RowSchema OutSchema : Schema} {In Out : Type}
    (source : Expr (Row RowSchema) PlainDate)
    (k : Expr PlainDate (Row OutSchema))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database OutSchema) Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.select
        ((source.compose date_add_twelve_months_leap_day_clampBuiltin).compose k))
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.select
        ((source.compose date_add_twelve_months_leap_day_clampUdf).compose k))
      Pipeline.nil) +++ post) input := by
  simp only [runPipeline_append]
  apply congrArg (runPipeline post)
  simp [runPipeline]
  apply DFOp_select_equiv_of_funext
  intro row
  exact date_add_twelve_months_leap_day_clamp_composeFuncEq source k row

theorem date_add_twelve_months_leap_day_clamp_orderBy
    {RowSchema : Schema} {In Out : Type}
    (source : Expr (Row RowSchema) PlainDate)
    (ascending : Bool)
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.orderBy
        [SortKey.byExpr
          (source.compose date_add_twelve_months_leap_day_clampBuiltin)
          ascending])
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.orderBy
        [SortKey.byExpr
          (source.compose date_add_twelve_months_leap_day_clampUdf)
          ascending])
      Pipeline.nil) +++ post) input := by
  simp only [runPipeline_append]
  apply congrArg (runPipeline post)
  simp [runPipeline]
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr,
    date_add_twelve_months_leap_day_clamp_rowFuncEq source]

theorem date_add_twelve_months_leap_day_clamp_groupBy
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    {In Out : Type}
    (source : Expr (Row RowSchema) PlainDate)
    (k : Expr PlainDate (Row KeySchema))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (GroupedDatabase KeySchema RowSchema) Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.groupBy
        ((source.compose date_add_twelve_months_leap_day_clampBuiltin).compose k))
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.groupBy
        ((source.compose date_add_twelve_months_leap_day_clampUdf).compose k))
      Pipeline.nil) +++ post) input := by
  simp only [runPipeline_append]
  apply congrArg (runPipeline post)
  simp [runPipeline]
  apply DFOp_groupBy_equiv_of_funext
  intro row
  exact date_add_twelve_months_leap_day_clamp_composeFuncEq source k row

theorem date_add_twelve_months_leap_day_clamp_dropDuplicates
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    {In Out : Type}
    (source : Expr (Row RowSchema) PlainDate)
    (k : Expr PlainDate (Row KeySchema))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.dropDuplicates
        ((source.compose date_add_twelve_months_leap_day_clampBuiltin).compose k))
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.dropDuplicates
        ((source.compose date_add_twelve_months_leap_day_clampUdf).compose k))
      Pipeline.nil) +++ post) input := by
  simp only [runPipeline_append]
  apply congrArg (runPipeline post)
  simp [runPipeline]
  apply DFOp_dropDuplicates_equiv_of_funext
  intro row
  exact date_add_twelve_months_leap_day_clamp_composeFuncEq source k row
