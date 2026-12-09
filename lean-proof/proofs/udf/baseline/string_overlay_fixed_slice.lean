import LeanDBProof.Lemma

open LeanDBProof

set_option linter.unusedSimpArgs false

noncomputable section

namespace LeanDBProof

def string_overlay_fixed_sliceBuiltin : Expr String String :=
  Expr.overlay Expr.id (Expr.lit "XY") (Expr.lit 2) (Expr.lit 3)

def string_overlay_fixed_sliceFn (x : String) : Option String :=
  some (String.ofList (x.toList.take 1) ++ "XY" ++
    String.ofList (x.toList.drop 4))

def string_overlay_fixed_sliceUdf : Expr String String :=
  Expr.udf "string_overlay_fixed_slice" string_overlay_fixed_sliceFn

theorem string_overlay_fixed_slice_funcEq (x : String) :
    runExpr string_overlay_fixed_sliceBuiltin x =
      runExpr string_overlay_fixed_sliceUdf x := by
  unfold string_overlay_fixed_sliceBuiltin string_overlay_fixed_sliceUdf
  unfold string_overlay_fixed_sliceFn
  dsimp [runExpr]

def string_overlay_fixed_sliceBuiltinOn
    {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name String] : Expr (Row RowSchema) String :=
  Expr.compose (Expr.byName name) string_overlay_fixed_sliceBuiltin

def string_overlay_fixed_sliceUdfOn
    {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name String] : Expr (Row RowSchema) String :=
  Expr.compose (Expr.byName name) string_overlay_fixed_sliceUdf

theorem string_overlay_fixed_slice_rowFuncEq
    {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name String] (row : Row RowSchema) :
    runExpr (string_overlay_fixed_sliceBuiltinOn name) row =
      runExpr (string_overlay_fixed_sliceUdfOn name) row := by
  unfold string_overlay_fixed_sliceBuiltinOn string_overlay_fixed_sliceUdfOn
  dsimp [runExpr]
  cases h : runExpr (Expr.byName name) row with
  | none => simp [h]
  | some x => simp [h, string_overlay_fixed_slice_funcEq x]

private theorem string_overlay_fixed_slice_pipeline_swap_of_DFOp_equiv
    {In Out : Type} {InputKind OutputKind : DataKind}
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    {op opAlt : DFOp InputKind OutputKind}
    (h : op ≈ opAlt) (x : In) :
    runPipeline (pre +++ Pipeline.consOp op Pipeline.nil +++ post) x =
      runPipeline (pre +++ Pipeline.consOp opAlt Pipeline.nil +++ post) x := by
  rw [runPipeline_append pre, runPipeline_append pre]
  rw [runPipeline_append (Pipeline.consOp op Pipeline.nil) post]
  rw [runPipeline_append (Pipeline.consOp opAlt Pipeline.nil) post]
  exact congrArg (fun y => runPipeline post y) (h (runPipeline pre x))

def string_overlay_fixed_sliceSelectExpr
    {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name String] :
    Expr (Row RowSchema) (Row [⟨name, String⟩]) :=
  Expr.consRow name (string_overlay_fixed_sliceBuiltinOn name) Expr.nilRow

def string_overlay_fixed_sliceSelectUdfExpr
    {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name String] :
    Expr (Row RowSchema) (Row [⟨name, String⟩]) :=
  Expr.consRow name (string_overlay_fixed_sliceUdfOn name) Expr.nilRow

theorem string_overlay_fixed_slice_selectExprEq
    {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name String] (row : Row RowSchema) :
    runExpr (string_overlay_fixed_sliceSelectExpr name) row =
      runExpr (string_overlay_fixed_sliceSelectUdfExpr name) row := by
  unfold string_overlay_fixed_sliceSelectExpr
  unfold string_overlay_fixed_sliceSelectUdfExpr
  dsimp [runExpr]
  rw [string_overlay_fixed_slice_rowFuncEq name row]

theorem string_overlay_fixed_slice_withColumnUpdate
    {In Out : Type} {RowSchema : Schema}
    [finder : FindCol RowSchema "a" String]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof String)).toType Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate "a"
        (string_overlay_fixed_sliceBuiltinOn "a" : Expr (Row RowSchema) String))
      Pipeline.nil +++ post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate "a"
        (string_overlay_fixed_sliceUdfOn "a" : Expr (Row RowSchema) String))
      Pipeline.nil +++ post) x := by
  apply string_overlay_fixed_slice_pipeline_swap_of_DFOp_equiv
  apply DFOp_withColumnUpdate_equiv_of_funext
  intro row
  exact string_overlay_fixed_slice_rowFuncEq "a" row

theorem string_overlay_fixed_slice_withColumnAdd
    {In Out : Type} {RowSchema : Schema}
    [FindCol RowSchema "a" String]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [⟨"a_overlay", String⟩])).toType Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd "a_overlay"
        (string_overlay_fixed_sliceBuiltinOn "a" : Expr (Row RowSchema) String))
      Pipeline.nil +++ post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd "a_overlay"
        (string_overlay_fixed_sliceUdfOn "a" : Expr (Row RowSchema) String))
      Pipeline.nil +++ post) x := by
  apply string_overlay_fixed_slice_pipeline_swap_of_DFOp_equiv
  apply DFOp_withColumnAdd_equiv_of_funext
  intro row
  exact string_overlay_fixed_slice_rowFuncEq "a" row

theorem string_overlay_fixed_slice_select
    {In Out : Type} {RowSchema : Schema}
    [FindCol RowSchema "a" String]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [⟨"a", String⟩]).toType Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select (string_overlay_fixed_sliceSelectExpr "a"))
      Pipeline.nil +++ post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select (string_overlay_fixed_sliceSelectUdfExpr "a"))
      Pipeline.nil +++ post) x := by
  apply string_overlay_fixed_slice_pipeline_swap_of_DFOp_equiv
  apply DFOp_select_equiv_of_funext
  intro row
  exact string_overlay_fixed_slice_selectExprEq "a" row

theorem string_overlay_fixed_slice_orderBy
    {In Out : Type} {RowSchema : Schema}
    [FindCol RowSchema "a" String]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy
        [SortKey.byExpr (string_overlay_fixed_sliceBuiltinOn "a") true])
      Pipeline.nil +++ post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy
        [SortKey.byExpr (string_overlay_fixed_sliceUdfOn "a") true])
      Pipeline.nil +++ post) x := by
  apply string_overlay_fixed_slice_pipeline_swap_of_DFOp_equiv
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr,
    string_overlay_fixed_slice_rowFuncEq "a" r1,
    string_overlay_fixed_slice_rowFuncEq "a" r2]

theorem string_overlay_fixed_slice_groupBy
    {In Out : Type} {RowSchema : Schema}
    [FindCol RowSchema "a" String]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [⟨"a", String⟩] RowSchema).toType Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy (string_overlay_fixed_sliceSelectExpr "a"))
      Pipeline.nil +++ post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy (string_overlay_fixed_sliceSelectUdfExpr "a"))
      Pipeline.nil +++ post) x := by
  apply string_overlay_fixed_slice_pipeline_swap_of_DFOp_equiv
  apply DFOp_groupBy_equiv_of_funext
  intro row
  exact string_overlay_fixed_slice_selectExprEq "a" row

theorem string_overlay_fixed_slice_dropDuplicates
    {In Out : Type} {RowSchema : Schema}
    [FindCol RowSchema "a" String]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates (string_overlay_fixed_sliceSelectExpr "a"))
      Pipeline.nil +++ post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates (string_overlay_fixed_sliceSelectUdfExpr "a"))
      Pipeline.nil +++ post) x := by
  apply string_overlay_fixed_slice_pipeline_swap_of_DFOp_equiv
  apply DFOp_dropDuplicates_equiv_of_funext
  intro row
  exact string_overlay_fixed_slice_selectExprEq "a" row

end LeanDBProof
