import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

noncomputable def date_day_of_year_by_timetupleBuiltin :
    Expr Std.Time.PlainDate Int :=
  Expr.dayOfYear

noncomputable def date_day_of_year_by_timetupleUdf :
    Expr Std.Time.PlainDate Int :=
  Expr.udf "date_day_of_year_by_timetuple" (fun x =>
    some (Std.Time.Internal.Bounded.LE.toInt x.dayOfYear))

theorem date_day_of_year_by_timetuple_funcEq
    (x : Std.Time.PlainDate) :
    runExpr date_day_of_year_by_timetupleBuiltin x =
      runExpr date_day_of_year_by_timetupleUdf x := by
  simp [date_day_of_year_by_timetupleBuiltin,
    date_day_of_year_by_timetupleUdf, runExpr,
    Std.Time.Internal.Bounded.LE.toInt]

noncomputable def date_day_of_year_by_timetupleBuiltinOnCol
    {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name Std.Time.PlainDate] :
    Expr (Row RowSchema) Int :=
  Expr.compose (Expr.byName name) date_day_of_year_by_timetupleBuiltin

noncomputable def date_day_of_year_by_timetupleUdfOnCol
    {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name Std.Time.PlainDate] :
    Expr (Row RowSchema) Int :=
  Expr.compose (Expr.byName name) date_day_of_year_by_timetupleUdf

theorem date_day_of_year_by_timetuple_colFuncEq
    {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name Std.Time.PlainDate]
    (row : Row RowSchema) :
    runExpr (date_day_of_year_by_timetupleBuiltinOnCol name) row =
      runExpr (date_day_of_year_by_timetupleUdfOnCol name) row := by
  simp [date_day_of_year_by_timetupleBuiltinOnCol,
    date_day_of_year_by_timetupleUdfOnCol, runExpr,
    date_day_of_year_by_timetuple_funcEq]

theorem runPipeline_consOp_context_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    {op opAlt : DFOp InputKind OutputKind}
    (h : DFOp.equiv op opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp op post) x =
      runPipeline (pre +++ Pipeline.consOp opAlt post) x := by
  rw [runPipeline_append, runPipeline_append]
  exact congrArg (fun y => runPipeline post y) (h (runPipeline pre x))

noncomputable def date_day_of_year_by_timetupleKeyExpr
    {RowSchema : Schema} (sourceName keyName : ColName)
    [FindCol RowSchema sourceName Std.Time.PlainDate]
    (e : Expr (Row RowSchema) Int) :
    Expr (Row RowSchema) (Row [⟨keyName, Int⟩]) :=
  Expr.consRow keyName e Expr.nilRow

theorem date_day_of_year_by_timetuple_withColumnUpdate
    {In Out : Type} {RowSchema : Schema} {oldType : Type}
    (sourceName targetName : ColName)
    [FindCol RowSchema sourceName Std.Time.PlainDate]
    [FindCol RowSchema targetName oldType]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (Schema.replaceAt (FindCol.proof (RowSchema := RowSchema)
        (name := targetName) (ColType := oldType)) Int)) Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate targetName
        (date_day_of_year_by_timetupleBuiltinOnCol sourceName)) post) x =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate targetName
          (date_day_of_year_by_timetupleUdfOnCol sourceName)) post) x := by
  exact runPipeline_consOp_context_of_DFOp_equiv
    (DFOp_withColumnUpdate_equiv_of_funext targetName (by
      intro row
      exact date_day_of_year_by_timetuple_colFuncEq sourceName row)) pre post x

theorem date_day_of_year_by_timetuple_withColumnAdd
    {In Out : Type} {RowSchema : Schema}
    (sourceName newName : ColName)
    [FindCol RowSchema sourceName Std.Time.PlainDate]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database (RowSchema ⊕ [⟨newName, Int⟩])) Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd newName
        (date_day_of_year_by_timetupleBuiltinOnCol sourceName)) post) x =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd newName
          (date_day_of_year_by_timetupleUdfOnCol sourceName)) post) x := by
  exact runPipeline_consOp_context_of_DFOp_equiv
    (DFOp_withColumnAdd_equiv_of_funext newName (by
      intro row
      exact date_day_of_year_by_timetuple_colFuncEq sourceName row)) pre post x

theorem date_day_of_year_by_timetuple_select
    {In Out : Type} {RowSchema : Schema}
    (sourceName outName : ColName)
    [FindCol RowSchema sourceName Std.Time.PlainDate]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database [⟨outName, Int⟩]) Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select (date_day_of_year_by_timetupleKeyExpr sourceName
        outName (date_day_of_year_by_timetupleBuiltinOnCol sourceName))) post) x =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (date_day_of_year_by_timetupleKeyExpr sourceName
          outName (date_day_of_year_by_timetupleUdfOnCol sourceName))) post) x := by
  exact runPipeline_consOp_context_of_DFOp_equiv
    (DFOp_select_equiv_of_funext (by
      intro row
      simp [date_day_of_year_by_timetupleKeyExpr, runExpr,
        date_day_of_year_by_timetuple_colFuncEq])) pre post x

theorem date_day_of_year_by_timetuple_groupBy
    {In Out : Type} {RowSchema : Schema}
    (sourceName keyName : ColName)
    [FindCol RowSchema sourceName Std.Time.PlainDate]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (GroupedDatabase [⟨keyName, Int⟩] RowSchema) Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy (date_day_of_year_by_timetupleKeyExpr sourceName
        keyName (date_day_of_year_by_timetupleBuiltinOnCol sourceName))) post) x =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (date_day_of_year_by_timetupleKeyExpr sourceName
          keyName (date_day_of_year_by_timetupleUdfOnCol sourceName))) post) x := by
  exact runPipeline_consOp_context_of_DFOp_equiv
    (DFOp_groupBy_equiv_of_funext (by
      intro row
      simp [date_day_of_year_by_timetupleKeyExpr, runExpr,
        date_day_of_year_by_timetuple_colFuncEq])) pre post x

theorem date_day_of_year_by_timetuple_dropDuplicates
    {In Out : Type} {RowSchema : Schema}
    (sourceName keyName : ColName)
    [FindCol RowSchema sourceName Std.Time.PlainDate]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates (date_day_of_year_by_timetupleKeyExpr
        sourceName keyName
        (date_day_of_year_by_timetupleBuiltinOnCol sourceName))) post) x =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (date_day_of_year_by_timetupleKeyExpr
          sourceName keyName
          (date_day_of_year_by_timetupleUdfOnCol sourceName))) post) x := by
  exact runPipeline_consOp_context_of_DFOp_equiv
    (DFOp_dropDuplicates_equiv_of_funext (by
      intro row
      simp [date_day_of_year_by_timetupleKeyExpr, runExpr,
        date_day_of_year_by_timetuple_colFuncEq])) pre post x

theorem date_day_of_year_by_timetuple_orderBy
    {In Out : Type} {RowSchema : Schema}
    (sourceName : ColName) (ascending : Bool)
    [FindCol RowSchema sourceName Std.Time.PlainDate]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr
        (date_day_of_year_by_timetupleBuiltinOnCol sourceName) ascending])
      post) x =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (date_day_of_year_by_timetupleUdfOnCol sourceName) ascending])
        post) x := by
  exact runPipeline_consOp_context_of_DFOp_equiv
    (DFOp_orderBy_equiv_of_funext (by
      intro r1 r2
      simp [SortKey.lexCompare, SortKey.byExpr,
        date_day_of_year_by_timetuple_colFuncEq])) pre post x

end LeanDBProof
