import LeanDBProof.Basic
import LeanDBProof.Domain
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def date_day_of_week_iso_remapBuiltin :
    Expr Std.Time.PlainDate Int :=
  Expr.dayOfWeek

noncomputable def date_day_of_week_iso_remapUdf :
    Expr Std.Time.PlainDate Int :=
  Expr.udf "date_day_of_week_iso_remap" fun x =>
    some (x.weekday.toOrdinal.val % 7 + 1)

noncomputable def date_day_of_week_iso_remapBuiltinCol {S : Schema}
    [FindCol S "a" Std.Time.PlainDate] : Expr (Row S) Int :=
  Expr.compose
    (Expr.col (FindCol.proof (RowSchema := S) (name := "a")))
    date_day_of_week_iso_remapBuiltin

noncomputable def date_day_of_week_iso_remapUdfCol {S : Schema}
    [FindCol S "a" Std.Time.PlainDate] : Expr (Row S) Int :=
  Expr.compose
    (Expr.col (FindCol.proof (RowSchema := S) (name := "a")))
    date_day_of_week_iso_remapUdf

noncomputable def date_day_of_week_iso_remapBuiltinRow {S : Schema}
    [FindCol S "a" Std.Time.PlainDate] :
    Expr (Row S) (Row [{ name := "a", type := Int }]) :=
  Expr.consRow "a" (date_day_of_week_iso_remapBuiltinCol (S := S))
    Expr.nilRow

noncomputable def date_day_of_week_iso_remapUdfRow {S : Schema}
    [FindCol S "a" Std.Time.PlainDate] :
    Expr (Row S) (Row [{ name := "a", type := Int }]) :=
  Expr.consRow "a" (date_day_of_week_iso_remapUdfCol (S := S)) Expr.nilRow

theorem date_day_of_week_iso_remap_funcEq (x : Std.Time.PlainDate) :
    runExpr date_day_of_week_iso_remapBuiltin x =
      runExpr date_day_of_week_iso_remapUdf x := by
  unfold date_day_of_week_iso_remapBuiltin date_day_of_week_iso_remapUdf
  unfold runExpr
  simp [Std.Time.PlainDate.sparkDayOfWeek]

theorem date_day_of_week_iso_remap_colFuncEq {S : Schema}
    [FindCol S "a" Std.Time.PlainDate] (row : Row S) :
    runExpr (date_day_of_week_iso_remapBuiltinCol (S := S)) row =
      runExpr (date_day_of_week_iso_remapUdfCol (S := S)) row := by
  unfold date_day_of_week_iso_remapBuiltinCol
  unfold date_day_of_week_iso_remapUdfCol
  unfold runExpr
  simp [date_day_of_week_iso_remap_funcEq]

theorem date_day_of_week_iso_remap_rowFuncEq {S : Schema}
    [FindCol S "a" Std.Time.PlainDate] (row : Row S) :
    runExpr (date_day_of_week_iso_remapBuiltinRow (S := S)) row =
      runExpr (date_day_of_week_iso_remapUdfRow (S := S)) row := by
  unfold date_day_of_week_iso_remapBuiltinRow
  unfold date_day_of_week_iso_remapUdfRow
  unfold runExpr
  simp [date_day_of_week_iso_remap_colFuncEq]

theorem date_day_of_week_iso_remap_orderLexEq {S : Schema}
    [FindCol S "a" Std.Time.PlainDate] (asc : Bool) (r1 r2 : Row S) :
    SortKey.lexCompare
        [SortKey.byExpr (date_day_of_week_iso_remapBuiltinCol (S := S)) asc]
        r1 r2 =
      SortKey.lexCompare
        [SortKey.byExpr (date_day_of_week_iso_remapUdfCol (S := S)) asc]
        r1 r2 := by
  simp [SortKey.lexCompare, SortKey.byExpr,
    date_day_of_week_iso_remap_colFuncEq]

theorem date_day_of_week_iso_remap_withColumnUpdate {In Out : Type}
    {S : Schema} [FindCol S "a" Std.Time.PlainDate] (name : ColName)
    {γ : Type} [FindCol S name γ] (pre : Pipeline In (Database S))
    (post : Pipeline
      (Database (Schema.replaceAt (FindCol.proof (RowSchema := S)
        (name := name)) Int)) Out) (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (date_day_of_week_iso_remapBuiltinCol (S := S))) post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (date_day_of_week_iso_remapUdfCol (S := S))) post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_withColumnUpdate_equiv_of_funext name
      date_day_of_week_iso_remap_colFuncEq) post (runPipeline pre input)

theorem date_day_of_week_iso_remap_withColumnAdd {In Out : Type}
    {S : Schema} [FindCol S "a" Std.Time.PlainDate]
    (name : ColName) (pre : Pipeline In (Database S))
    (post : Pipeline (Database (S ⊕ [{ name := name, type := Int }])) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (date_day_of_week_iso_remapBuiltinCol (S := S))) post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (date_day_of_week_iso_remapUdfCol (S := S))) post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_withColumnAdd_equiv_of_funext name
      date_day_of_week_iso_remap_colFuncEq) post (runPipeline pre input)

theorem date_day_of_week_iso_remap_select {In Out : Type}
    {S : Schema} [FindCol S "a" Std.Time.PlainDate]
    (pre : Pipeline In (Database S))
    (post : Pipeline (Database [{ name := "a", type := Int }]) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select (date_day_of_week_iso_remapBuiltinRow (S := S))) post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select (date_day_of_week_iso_remapUdfRow (S := S))) post)
        input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_select_equiv_of_funext date_day_of_week_iso_remap_rowFuncEq)
    post (runPipeline pre input)

theorem date_day_of_week_iso_remap_orderBy {In Out : Type}
    {S : Schema} [FindCol S "a" Std.Time.PlainDate] (asc : Bool)
    (pre : Pipeline In (Database S)) (post : Pipeline (Database S) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (date_day_of_week_iso_remapBuiltinCol (S := S)) asc]) post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (date_day_of_week_iso_remapUdfCol (S := S)) asc]) post)
        input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_orderBy_equiv_of_funext
      (date_day_of_week_iso_remap_orderLexEq asc))
    post (runPipeline pre input)

theorem date_day_of_week_iso_remap_groupBy {In Out : Type}
    {S : Schema} [FindCol S "a" Std.Time.PlainDate]
    (pre : Pipeline In (Database S))
    (post : Pipeline
      (GroupedDatabase [{ name := "a", type := Int }] S) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy (date_day_of_week_iso_remapBuiltinRow (S := S)))
          post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy (date_day_of_week_iso_remapUdfRow (S := S)))
          post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_groupBy_equiv_of_funext date_day_of_week_iso_remap_rowFuncEq)
    post (runPipeline pre input)

theorem date_day_of_week_iso_remap_dropDuplicates {In Out : Type}
    {S : Schema} [FindCol S "a" Std.Time.PlainDate]
    (pre : Pipeline In (Database S)) (post : Pipeline (Database S) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (date_day_of_week_iso_remapBuiltinRow (S := S))) post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (date_day_of_week_iso_remapUdfRow (S := S))) post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_dropDuplicates_equiv_of_funext
      date_day_of_week_iso_remap_rowFuncEq) post (runPipeline pre input)
