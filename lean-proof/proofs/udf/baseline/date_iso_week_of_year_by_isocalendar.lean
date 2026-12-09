import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

noncomputable def date_iso_week_of_year_by_isocalendarBuiltin :
    Expr Std.Time.PlainDate Int :=
  Expr.weekOfYear

noncomputable def date_iso_week_of_year_by_isocalendarUdf :
    Expr Std.Time.PlainDate Int :=
  Expr.udf "date_iso_week_of_year_by_isocalendar" (fun x =>
    some x.weekOfYear.toInt)

theorem date_iso_week_of_year_by_isocalendar_funcEq
    (x : Std.Time.PlainDate) :
    runExpr date_iso_week_of_year_by_isocalendarBuiltin x =
      runExpr date_iso_week_of_year_by_isocalendarUdf x := by
  unfold date_iso_week_of_year_by_isocalendarBuiltin
  unfold date_iso_week_of_year_by_isocalendarUdf
  unfold runExpr
  simp [Std.Time.Internal.Bounded.LE.toInt]

noncomputable def date_iso_week_of_year_by_isocalendarBuiltinOnA
    {RowSchema : Schema} [FindCol RowSchema "a" Std.Time.PlainDate] :
    Expr (Row RowSchema) Int :=
  Expr.compose (Expr.byName "a")
    date_iso_week_of_year_by_isocalendarBuiltin

noncomputable def date_iso_week_of_year_by_isocalendarUdfOnA
    {RowSchema : Schema} [FindCol RowSchema "a" Std.Time.PlainDate] :
    Expr (Row RowSchema) Int :=
  Expr.compose (Expr.byName "a")
    date_iso_week_of_year_by_isocalendarUdf

theorem date_iso_week_of_year_by_isocalendar_rowFuncEq
    {RowSchema : Schema} [FindCol RowSchema "a" Std.Time.PlainDate]
    (row : Row RowSchema) :
    runExpr (@date_iso_week_of_year_by_isocalendarBuiltinOnA RowSchema
        (by infer_instance)) row =
      runExpr (@date_iso_week_of_year_by_isocalendarUdfOnA RowSchema
        (by infer_instance)) row := by
  unfold date_iso_week_of_year_by_isocalendarBuiltinOnA
  unfold date_iso_week_of_year_by_isocalendarUdfOnA
  change (runExpr (Expr.byName "a") row).bind
      (runExpr date_iso_week_of_year_by_isocalendarBuiltin) =
    (runExpr (Expr.byName "a") row).bind
      (runExpr date_iso_week_of_year_by_isocalendarUdf)
  cases runExpr (Expr.byName "a") row with
  | none => simp
  | some d => simp [date_iso_week_of_year_by_isocalendar_funcEq d]

noncomputable def date_iso_week_of_year_by_isocalendarRowBuiltin
    {RowSchema : Schema} [FindCol RowSchema "a" Std.Time.PlainDate]
    (name : ColName) : Expr (Row RowSchema) (Row [⟨name, Int⟩]) :=
  Expr.consRow name date_iso_week_of_year_by_isocalendarBuiltinOnA
    Expr.nilRow

noncomputable def date_iso_week_of_year_by_isocalendarRowUdf
    {RowSchema : Schema} [FindCol RowSchema "a" Std.Time.PlainDate]
    (name : ColName) : Expr (Row RowSchema) (Row [⟨name, Int⟩]) :=
  Expr.consRow name date_iso_week_of_year_by_isocalendarUdfOnA
    Expr.nilRow

theorem date_iso_week_of_year_by_isocalendar_keyFuncEq
    {RowSchema : Schema} [FindCol RowSchema "a" Std.Time.PlainDate]
    (name : ColName) (row : Row RowSchema) :
    runExpr (date_iso_week_of_year_by_isocalendarRowBuiltin
        (RowSchema := RowSchema) name) row =
      runExpr (date_iso_week_of_year_by_isocalendarRowUdf
        (RowSchema := RowSchema) name) row := by
  unfold date_iso_week_of_year_by_isocalendarRowBuiltin
  unfold date_iso_week_of_year_by_isocalendarRowUdf
  change Option.map (fun r =>
      (runExpr date_iso_week_of_year_by_isocalendarBuiltinOnA row, r))
      (runExpr (Expr.nilRow : Expr (Row RowSchema) (Row [])) row) =
    Option.map (fun r =>
      (runExpr date_iso_week_of_year_by_isocalendarUdfOnA row, r))
      (runExpr (Expr.nilRow : Expr (Row RowSchema) (Row [])) row)
  rw [date_iso_week_of_year_by_isocalendar_rowFuncEq row]

theorem date_iso_week_of_year_by_isocalendar_pipeline_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    {op opAlt : DFOp InputKind OutputKind} (h : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp op Pipeline.nil +++ post) x =
      runPipeline (pre +++ Pipeline.consOp opAlt Pipeline.nil +++ post) x := by
  simp only [runPipeline_append]
  change runPipeline post (runDFOp op (runPipeline pre x)) =
    runPipeline post (runDFOp opAlt (runPipeline pre x))
  rw [h]

theorem date_iso_week_of_year_by_isocalendar_withColumnUpdate
    {RowSchema : Schema} [FindCol RowSchema "a" Std.Time.PlainDate]
    {In Out α : Type} (name : ColName) [finder : FindCol RowSchema name α]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof Int)).toType Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate name
        (@date_iso_week_of_year_by_isocalendarBuiltinOnA RowSchema
          (by infer_instance))) Pipeline.nil +++ post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate name
        (@date_iso_week_of_year_by_isocalendarUdfOnA RowSchema
          (by infer_instance))) Pipeline.nil +++ post) x := by
  apply date_iso_week_of_year_by_isocalendar_pipeline_of_DFOp_equiv
  apply DFOp_withColumnUpdate_equiv_of_funext
  intro row
  exact date_iso_week_of_year_by_isocalendar_rowFuncEq row

theorem date_iso_week_of_year_by_isocalendar_withColumnAdd
    {RowSchema : Schema} [FindCol RowSchema "a" Std.Time.PlainDate]
    {In Out : Type} (name : ColName)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [⟨name, Int⟩])).toType Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd name
        (@date_iso_week_of_year_by_isocalendarBuiltinOnA RowSchema
          (by infer_instance))) Pipeline.nil +++ post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd name
        (@date_iso_week_of_year_by_isocalendarUdfOnA RowSchema
          (by infer_instance))) Pipeline.nil +++ post) x := by
  apply date_iso_week_of_year_by_isocalendar_pipeline_of_DFOp_equiv
  apply DFOp_withColumnAdd_equiv_of_funext
  intro row
  exact date_iso_week_of_year_by_isocalendar_rowFuncEq row

theorem date_iso_week_of_year_by_isocalendar_select
    {RowSchema : Schema} [FindCol RowSchema "a" Std.Time.PlainDate]
    {In Out : Type} (name : ColName)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [⟨name, Int⟩]).toType Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select
        (date_iso_week_of_year_by_isocalendarRowBuiltin
          (RowSchema := RowSchema) name)) Pipeline.nil +++ post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select
        (date_iso_week_of_year_by_isocalendarRowUdf
          (RowSchema := RowSchema) name)) Pipeline.nil +++ post) x := by
  apply date_iso_week_of_year_by_isocalendar_pipeline_of_DFOp_equiv
  apply DFOp_select_equiv_of_funext
  intro row
  exact date_iso_week_of_year_by_isocalendar_keyFuncEq name row

theorem date_iso_week_of_year_by_isocalendar_orderBy
    {RowSchema : Schema} [FindCol RowSchema "a" Std.Time.PlainDate]
    {In Out : Type} (ascending : Bool)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr
        (@date_iso_week_of_year_by_isocalendarBuiltinOnA RowSchema
          (by infer_instance)) ascending]) Pipeline.nil +++ post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr
        (@date_iso_week_of_year_by_isocalendarUdfOnA RowSchema
          (by infer_instance)) ascending]) Pipeline.nil +++ post) x := by
  apply date_iso_week_of_year_by_isocalendar_pipeline_of_DFOp_equiv
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr,
    date_iso_week_of_year_by_isocalendar_rowFuncEq r1,
    date_iso_week_of_year_by_isocalendar_rowFuncEq r2]

theorem date_iso_week_of_year_by_isocalendar_groupBy
    {RowSchema : Schema} [FindCol RowSchema "a" Std.Time.PlainDate]
    {In Out : Type} (name : ColName)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [⟨name, Int⟩] RowSchema).toType Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy
        (date_iso_week_of_year_by_isocalendarRowBuiltin
          (RowSchema := RowSchema) name)) Pipeline.nil +++ post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy
        (date_iso_week_of_year_by_isocalendarRowUdf
          (RowSchema := RowSchema) name)) Pipeline.nil +++ post) x := by
  apply date_iso_week_of_year_by_isocalendar_pipeline_of_DFOp_equiv
  apply DFOp_groupBy_equiv_of_funext
  intro row
  exact date_iso_week_of_year_by_isocalendar_keyFuncEq name row

theorem date_iso_week_of_year_by_isocalendar_dropDuplicates
    {RowSchema : Schema} [FindCol RowSchema "a" Std.Time.PlainDate]
    {In Out : Type} (name : ColName)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates
        (date_iso_week_of_year_by_isocalendarRowBuiltin
          (RowSchema := RowSchema) name)) Pipeline.nil +++ post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates
        (date_iso_week_of_year_by_isocalendarRowUdf
          (RowSchema := RowSchema) name)) Pipeline.nil +++ post) x := by
  apply date_iso_week_of_year_by_isocalendar_pipeline_of_DFOp_equiv
  apply DFOp_dropDuplicates_equiv_of_funext
  intro row
  exact date_iso_week_of_year_by_isocalendar_keyFuncEq name row

end LeanDBProof
