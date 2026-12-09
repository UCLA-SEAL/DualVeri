import LeanDBProof.Basic
import LeanDBProof.Lemma

open LeanDBProof

noncomputable def int_at_least_two_non_nulls3Builtin : Expr Int Bool :=
  Expr.ge (Expr.lit (3 : Int)) (Expr.lit (2 : Int))

noncomputable def int_at_least_two_non_nulls3Udf : Expr Int Bool :=
  Expr.udf "int_at_least_two_non_nulls3" (fun _ =>
    some ((((1 : Int) + (1 : Int) + (1 : Int)) >= (2 : Int))))

theorem int_at_least_two_non_nulls3_funcEq (x : Int) :
    runExpr int_at_least_two_non_nulls3Builtin x =
      runExpr int_at_least_two_non_nulls3Udf x := by
  simp [int_at_least_two_non_nulls3Builtin,
    int_at_least_two_non_nulls3Udf, runExpr]
  decide

noncomputable def int_at_least_two_non_nulls3RowBuiltin
    {RowSchema : Schema} {inputCol : ColName}
    [FindCol RowSchema inputCol Int] : Expr (Row RowSchema) Bool :=
  Expr.compose (Expr.col (FindCol.proof (name := inputCol)))
    int_at_least_two_non_nulls3Builtin

noncomputable def int_at_least_two_non_nulls3RowUdf
    {RowSchema : Schema} {inputCol : ColName}
    [FindCol RowSchema inputCol Int] : Expr (Row RowSchema) Bool :=
  Expr.compose (Expr.col (FindCol.proof (name := inputCol)))
    int_at_least_two_non_nulls3Udf

theorem int_at_least_two_non_nulls3_row_funcEq
    {RowSchema : Schema} {inputCol : ColName}
    [FindCol RowSchema inputCol Int] (row : Row RowSchema) :
    runExpr (int_at_least_two_non_nulls3RowBuiltin
      (RowSchema := RowSchema) (inputCol := inputCol)) row =
      runExpr (int_at_least_two_non_nulls3RowUdf
        (RowSchema := RowSchema) (inputCol := inputCol)) row := by
  simp [int_at_least_two_non_nulls3RowBuiltin,
    int_at_least_two_non_nulls3RowUdf, runExpr]
  cases Row.getCol (FindCol.proof (name := inputCol)) row <;>
    simp [int_at_least_two_non_nulls3_funcEq]

noncomputable def int_at_least_two_non_nulls3KeyBuiltin
    {RowSchema : Schema} {inputCol outCol : ColName}
    [FindCol RowSchema inputCol Int] :
    Expr (Row RowSchema) (Row [{ name := outCol, type := Bool }]) :=
  Expr.consRow outCol
    (int_at_least_two_non_nulls3RowBuiltin
      (RowSchema := RowSchema) (inputCol := inputCol)) Expr.nilRow

noncomputable def int_at_least_two_non_nulls3KeyUdf
    {RowSchema : Schema} {inputCol outCol : ColName}
    [FindCol RowSchema inputCol Int] :
    Expr (Row RowSchema) (Row [{ name := outCol, type := Bool }]) :=
  Expr.consRow outCol
    (int_at_least_two_non_nulls3RowUdf
      (RowSchema := RowSchema) (inputCol := inputCol)) Expr.nilRow

theorem int_at_least_two_non_nulls3_key_funcEq
    {RowSchema : Schema} {inputCol outCol : ColName}
    [FindCol RowSchema inputCol Int] (row : Row RowSchema) :
    runExpr (int_at_least_two_non_nulls3KeyBuiltin
      (RowSchema := RowSchema) (inputCol := inputCol) (outCol := outCol)) row =
      runExpr (int_at_least_two_non_nulls3KeyUdf
        (RowSchema := RowSchema) (inputCol := inputCol)
        (outCol := outCol)) row := by
  simp [int_at_least_two_non_nulls3KeyBuiltin,
    int_at_least_two_non_nulls3KeyUdf, runExpr,
    int_at_least_two_non_nulls3_row_funcEq]

theorem int_at_least_two_non_nulls3_pipeline_congr
    {In Out : Type} {InputKind OutputKind : DataKind}
    {op opAlt : DFOp InputKind OutputKind} (h : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp op post) x =
      runPipeline (pre +++ Pipeline.consOp opAlt post) x := by
  simp [runPipeline_append, runPipeline]
  rw [h (runPipeline pre x)]

theorem int_at_least_two_non_nulls3_withColumnUpdate_pipeline
    {In Out Old : Type} {RowSchema : Schema}
    {inputCol updateCol : ColName}
    [FindCol RowSchema inputCol Int]
    [finder : FindCol RowSchema updateCol Old]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof Bool)).toType Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate updateCol
        (int_at_least_two_non_nulls3RowBuiltin
          (RowSchema := RowSchema) (inputCol := inputCol))) post) x =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate updateCol
          (int_at_least_two_non_nulls3RowUdf
            (RowSchema := RowSchema) (inputCol := inputCol))) post) x := by
  apply int_at_least_two_non_nulls3_pipeline_congr
  apply DFOp_withColumnUpdate_equiv_of_funext
  exact int_at_least_two_non_nulls3_row_funcEq

theorem int_at_least_two_non_nulls3_filter_pipeline
    {In Out : Type} {RowSchema : Schema} {inputCol : ColName}
    [FindCol RowSchema inputCol Int]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.filter (int_at_least_two_non_nulls3RowBuiltin
        (RowSchema := RowSchema) (inputCol := inputCol))) post) x =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (int_at_least_two_non_nulls3RowUdf
          (RowSchema := RowSchema) (inputCol := inputCol))) post) x := by
  apply int_at_least_two_non_nulls3_pipeline_congr
  apply DFOp_filter_equiv_of_funext
  exact int_at_least_two_non_nulls3_row_funcEq

theorem int_at_least_two_non_nulls3_withColumnAdd_pipeline
    {In Out : Type} {RowSchema : Schema} {inputCol newCol : ColName}
    [FindCol RowSchema inputCol Int]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := newCol, type := Bool }])).toType
      Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd newCol
        (int_at_least_two_non_nulls3RowBuiltin
          (RowSchema := RowSchema) (inputCol := inputCol))) post) x =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd newCol
          (int_at_least_two_non_nulls3RowUdf
            (RowSchema := RowSchema) (inputCol := inputCol))) post) x := by
  apply int_at_least_two_non_nulls3_pipeline_congr
  apply DFOp_withColumnAdd_equiv_of_funext
  exact int_at_least_two_non_nulls3_row_funcEq

theorem int_at_least_two_non_nulls3_select_pipeline
    {In Out : Type} {RowSchema : Schema} {inputCol outCol : ColName}
    [FindCol RowSchema inputCol Int]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := outCol, type := Bool }]).toType Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select (int_at_least_two_non_nulls3KeyBuiltin
        (RowSchema := RowSchema) (inputCol := inputCol) (outCol := outCol)))
      post) x =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (int_at_least_two_non_nulls3KeyUdf
          (RowSchema := RowSchema) (inputCol := inputCol)
          (outCol := outCol))) post) x := by
  apply int_at_least_two_non_nulls3_pipeline_congr
  apply DFOp_select_equiv_of_funext
  exact int_at_least_two_non_nulls3_key_funcEq

theorem int_at_least_two_non_nulls3_orderBy_pipeline
    {In Out : Type} {RowSchema : Schema} {inputCol : ColName}
    [FindCol RowSchema inputCol Int]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr (RowSchema := RowSchema)
        (int_at_least_two_non_nulls3RowBuiltin
          (RowSchema := RowSchema) (inputCol := inputCol)) true]) post) x =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (RowSchema := RowSchema)
          (int_at_least_two_non_nulls3RowUdf
            (RowSchema := RowSchema) (inputCol := inputCol)) true]) post) x := by
  apply int_at_least_two_non_nulls3_pipeline_congr
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr,
    int_at_least_two_non_nulls3_row_funcEq]

theorem int_at_least_two_non_nulls3_groupBy_pipeline
    {In Out : Type} {RowSchema : Schema} {inputCol keyCol : ColName}
    [FindCol RowSchema inputCol Int]
    [DecidableEq (Row [{ name := keyCol, type := Bool }])]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := keyCol, type := Bool }] RowSchema).toType
      Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy (int_at_least_two_non_nulls3KeyBuiltin
        (RowSchema := RowSchema) (inputCol := inputCol) (outCol := keyCol)))
      post) x =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (int_at_least_two_non_nulls3KeyUdf
          (RowSchema := RowSchema) (inputCol := inputCol)
          (outCol := keyCol))) post) x := by
  apply int_at_least_two_non_nulls3_pipeline_congr
  apply DFOp_groupBy_equiv_of_funext
  exact int_at_least_two_non_nulls3_key_funcEq

theorem int_at_least_two_non_nulls3_dropDuplicates_pipeline
    {In Out : Type} {RowSchema : Schema} {inputCol keyCol : ColName}
    [FindCol RowSchema inputCol Int]
    [DecidableEq (Row [{ name := keyCol, type := Bool }])]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates (int_at_least_two_non_nulls3KeyBuiltin
        (RowSchema := RowSchema) (inputCol := inputCol) (outCol := keyCol)))
      post) x =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (int_at_least_two_non_nulls3KeyUdf
          (RowSchema := RowSchema) (inputCol := inputCol)
          (outCol := keyCol))) post) x := by
  apply int_at_least_two_non_nulls3_pipeline_congr
  apply DFOp_dropDuplicates_equiv_of_funext
  exact int_at_least_two_non_nulls3_key_funcEq
