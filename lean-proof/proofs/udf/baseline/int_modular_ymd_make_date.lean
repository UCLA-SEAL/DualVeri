import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def int_modular_ymd_make_dateBuiltin {RowSchema : Schema}
    [FindCol RowSchema "a" Int] [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int] : Expr (Row RowSchema) Std.Time.PlainDate :=
  Expr.makeDate
    (Expr.add (Expr.lit (2000 : Int))
      (Expr.mod (Expr.byName "a" : Expr (Row RowSchema) Int)
        (Expr.lit (50 : Int))))
    (Expr.add (Expr.lit (1 : Int))
      (Expr.mod (Expr.byName "b" : Expr (Row RowSchema) Int)
        (Expr.lit (12 : Int))))
    (Expr.add (Expr.lit (1 : Int))
      (Expr.mod (Expr.byName "c" : Expr (Row RowSchema) Int)
        (Expr.lit (28 : Int))))

noncomputable def int_modular_ymd_make_dateUdf {RowSchema : Schema}
    [finderA : FindCol RowSchema "a" Int]
    [finderB : FindCol RowSchema "b" Int]
    [finderC : FindCol RowSchema "c" Int] :
    Expr (Row RowSchema) Std.Time.PlainDate :=
  Expr.udf "int_modular_ymd_make_date" fun row =>
    match Row.getCol finderA.proof row with
    | none => none
    | some x =>
      match Row.getCol finderB.proof row with
      | none => none
      | some y =>
        match Row.getCol finderC.proof row with
        | none => none
        | some z =>
          Std.Time.PlainDate.ofInts (2000 + (x % 50))
            (1 + (y % 12)) (1 + (z % 28))

theorem int_modular_ymd_make_date_funcEq {RowSchema : Schema}
    [FindCol RowSchema "a" Int] [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int] (row : Row RowSchema) :
    runExpr (int_modular_ymd_make_dateBuiltin :
        Expr (Row RowSchema) Std.Time.PlainDate) row =
      runExpr (int_modular_ymd_make_dateUdf :
        Expr (Row RowSchema) Std.Time.PlainDate) row := by
  cases ha : Row.getCol (FindCol.proof : ColumnRef RowSchema "a" Int) row
  · simp [int_modular_ymd_make_dateBuiltin, int_modular_ymd_make_dateUdf,
      Expr.byName, runExpr, ha]
  · cases hb : Row.getCol (FindCol.proof : ColumnRef RowSchema "b" Int) row
    · simp [int_modular_ymd_make_dateBuiltin, int_modular_ymd_make_dateUdf,
        Expr.byName, runExpr, ha, hb]
    · cases hc : Row.getCol (FindCol.proof : ColumnRef RowSchema "c" Int) row
      · simp [int_modular_ymd_make_dateBuiltin, int_modular_ymd_make_dateUdf,
          Expr.byName, runExpr, ha, hb, hc]
      · simp [int_modular_ymd_make_dateBuiltin, int_modular_ymd_make_dateUdf,
          Expr.byName, runExpr, ha, hb, hc]

theorem runPipeline_context_of_DFOp_equiv {In Out : Type}
    {InputKind OutputKind : DataKind} {op opAlt : DFOp InputKind OutputKind}
    (h : op ≈ opAlt) (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact congrArg (runPipeline post) (h (runPipeline pre input))

theorem int_modular_ymd_make_date_withColumnUpdate {In Out γ : Type}
    {RowSchema : Schema} [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int] [FindCol RowSchema "c" Int]
    (name : ColName) [FindCol RowSchema name γ]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat (Schema.replaceAt FindCol.proof
        Std.Time.PlainDate)).toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate name int_modular_ymd_make_dateBuiltin) post)
      input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate name int_modular_ymd_make_dateUdf) post)
      input := by
  apply runPipeline_context_of_DFOp_equiv
  apply DFOp_withColumnUpdate_equiv_of_funext
  intro row
  exact int_modular_ymd_make_date_funcEq row

theorem int_modular_ymd_make_date_withColumnAdd {In Out : Type}
    {RowSchema : Schema} [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int] [FindCol RowSchema "c" Int]
    (name : ColName) (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat (RowSchema ⊕
        [⟨name, Std.Time.PlainDate⟩])).toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd name int_modular_ymd_make_dateBuiltin) post)
      input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd name int_modular_ymd_make_dateUdf) post)
      input := by
  apply runPipeline_context_of_DFOp_equiv
  apply DFOp_withColumnAdd_equiv_of_funext
  intro row
  exact int_modular_ymd_make_date_funcEq row

noncomputable def int_modular_ymd_make_dateRowExpr {RowSchema : Schema}
    [FindCol RowSchema "a" Int] [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int] (name : ColName) :
    Expr (Row RowSchema) (Row [⟨name, Std.Time.PlainDate⟩]) :=
  Expr.consRow name int_modular_ymd_make_dateBuiltin Expr.nilRow

noncomputable def int_modular_ymd_make_dateRowExprUdf {RowSchema : Schema}
    [FindCol RowSchema "a" Int] [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int] (name : ColName) :
    Expr (Row RowSchema) (Row [⟨name, Std.Time.PlainDate⟩]) :=
  Expr.consRow name int_modular_ymd_make_dateUdf Expr.nilRow

theorem int_modular_ymd_make_date_rowExprEq {RowSchema : Schema}
    [FindCol RowSchema "a" Int] [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int] (name : ColName) (row : Row RowSchema) :
    runExpr (int_modular_ymd_make_dateRowExpr (RowSchema := RowSchema)
        name) row =
      runExpr (int_modular_ymd_make_dateRowExprUdf (RowSchema := RowSchema)
        name) row := by
  simp [int_modular_ymd_make_dateRowExpr,
    int_modular_ymd_make_dateRowExprUdf, runExpr,
    int_modular_ymd_make_date_funcEq row]

theorem int_modular_ymd_make_date_select {In Out : Type}
    {RowSchema : Schema} [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int] [FindCol RowSchema "c" Int]
    (name : ColName) (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat
        [⟨name, Std.Time.PlainDate⟩]).toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select (int_modular_ymd_make_dateRowExpr name)) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select (int_modular_ymd_make_dateRowExprUdf name)) post) input := by
  apply runPipeline_context_of_DFOp_equiv
  apply DFOp_select_equiv_of_funext
  intro row
  exact int_modular_ymd_make_date_rowExprEq name row

theorem int_modular_ymd_make_date_orderBy {In Out : Type}
    {RowSchema : Schema} [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int] [FindCol RowSchema "c" Int]
    (ascending : Bool) (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr int_modular_ymd_make_dateBuiltin
        ascending]) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr int_modular_ymd_make_dateUdf
        ascending]) post) input := by
  apply runPipeline_context_of_DFOp_equiv
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr,
    int_modular_ymd_make_date_funcEq]

theorem int_modular_ymd_make_date_groupBy {In Out : Type}
    {RowSchema : Schema} [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int] [FindCol RowSchema "c" Int]
    (name : ColName) (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.grouped
        [⟨name, Std.Time.PlainDate⟩] RowSchema).toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy (int_modular_ymd_make_dateRowExpr name)) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy (int_modular_ymd_make_dateRowExprUdf name)) post) input := by
  apply runPipeline_context_of_DFOp_equiv
  apply DFOp_groupBy_equiv_of_funext
  intro row
  exact int_modular_ymd_make_date_rowExprEq name row

theorem int_modular_ymd_make_date_dropDuplicates {In Out : Type}
    {RowSchema : Schema} [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int] [FindCol RowSchema "c" Int]
    (name : ColName) (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates (int_modular_ymd_make_dateRowExpr name)) post)
      input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates (int_modular_ymd_make_dateRowExprUdf name)) post)
      input := by
  apply runPipeline_context_of_DFOp_equiv
  apply DFOp_dropDuplicates_equiv_of_funext
  intro row
  exact int_modular_ymd_make_date_rowExprEq name row
