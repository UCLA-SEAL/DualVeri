import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

noncomputable def bool_implication_case_whenBuiltin :
    Expr (Option Bool × Bool) Bool :=
  let a : Expr (Option Bool × Bool) (Option Bool) := Expr.fst
  let b : Expr (Option Bool × Bool) Bool := Expr.snd
  Expr.when (Expr.compose a Expr.isNull)
    Expr.null
    (Expr.when (Expr.eq a (Expr.lit (some true))) b (Expr.lit true))

noncomputable def bool_implication_case_whenUdf :
    Expr (Option Bool × Bool) Bool :=
  Expr.udf "bool_implication_case_when" (fun xy =>
    match xy.1 with
    | none => none
    | some true => some xy.2
    | some false => some true)

theorem bool_implication_case_when_funcEq
    (xy : Option Bool × Bool) :
    runExpr bool_implication_case_whenBuiltin xy =
      runExpr bool_implication_case_whenUdf xy := by
  rcases xy with ⟨x, y⟩
  cases x with
  | none =>
      cases y <;> simp [bool_implication_case_whenBuiltin,
        bool_implication_case_whenUdf, runExpr]
  | some x =>
      cases x <;> cases y <;> simp [bool_implication_case_whenBuiltin,
        bool_implication_case_whenUdf, runExpr]

theorem bool_implication_case_when_compEq {α : Type}
    (e : Expr α (Option Bool × Bool)) (x : α) :
    runExpr (Expr.compose e bool_implication_case_whenBuiltin) x =
      runExpr (Expr.compose e bool_implication_case_whenUdf) x := by
  cases h : runExpr e x with
  | none => simp [runExpr, h]
  | some xy =>
      simp [runExpr, h, bool_implication_case_when_funcEq xy]

theorem pipeline_context_swap_one
    {InputKind OutputKind : DataKind} {In Out : Type}
    {op opAlt : DFOp InputKind OutputKind}
    (h : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (input : In) :
    runPipeline ((pre +++ Pipeline.consOp op Pipeline.nil) +++ post) input =
      runPipeline
        ((pre +++ Pipeline.consOp opAlt Pipeline.nil) +++ post) input := by
  rw [runPipeline_append, runPipeline_append]
  rw [runPipeline_append, runPipeline_append]
  change runPipeline post (runDFOp op (runPipeline pre input)) =
    runPipeline post (runDFOp opAlt (runPipeline pre input))
  exact congrArg (runPipeline post) (h (runPipeline pre input))

theorem bool_implication_case_when_withColumnUpdate
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    {Old : Type} [finder : FindCol RowSchema name Old]
    (e : Expr (Row RowSchema) (Option Bool × Bool))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof Bool)).toType Out)
    (input : In) :
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate name
          (Expr.compose e bool_implication_case_whenBuiltin))
        Pipeline.nil) +++ post) input =
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate name
          (Expr.compose e bool_implication_case_whenUdf))
        Pipeline.nil) +++ post) input := by
  exact pipeline_context_swap_one
    (DFOp_withColumnUpdate_equiv_of_funext name
      (bool_implication_case_when_compEq e)) pre post input

theorem bool_implication_case_when_filter
    {RowSchema : Schema} {In Out : Type}
    (e : Expr (Row RowSchema) (Option Bool × Bool))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose e bool_implication_case_whenBuiltin))
        Pipeline.nil) +++ post) input =
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose e bool_implication_case_whenUdf))
        Pipeline.nil) +++ post) input := by
  exact pipeline_context_swap_one
    (DFOp_filter_equiv_of_funext
      (bool_implication_case_when_compEq e)) pre post input

theorem bool_implication_case_when_withColumnAdd
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    (e : Expr (Row RowSchema) (Option Bool × Bool))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := name, type := Bool }])).toType
      Out)
    (input : In) :
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name
          (Expr.compose e bool_implication_case_whenBuiltin))
        Pipeline.nil) +++ post) input =
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name
          (Expr.compose e bool_implication_case_whenUdf))
        Pipeline.nil) +++ post) input := by
  exact pipeline_context_swap_one
    (DFOp_withColumnAdd_equiv_of_funext name
      (bool_implication_case_when_compEq e)) pre post input

def bool_implication_case_when_rowExpr {α : Type} (name : ColName)
    (v : Expr α Bool) : Expr α (Row [{ name := name, type := Bool }]) :=
  Expr.consRow name v Expr.nilRow

theorem bool_implication_case_when_rowExprEq {α : Type} (name : ColName)
    (e : Expr α (Option Bool × Bool)) (x : α) :
    runExpr (bool_implication_case_when_rowExpr name
      (Expr.compose e bool_implication_case_whenBuiltin)) x =
    runExpr (bool_implication_case_when_rowExpr name
      (Expr.compose e bool_implication_case_whenUdf)) x := by
  simp [bool_implication_case_when_rowExpr, runExpr]
  exact congrArg (fun z => (z, ()))
    (bool_implication_case_when_compEq e x)

theorem bool_implication_case_when_select
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    (e : Expr (Row RowSchema) (Option Bool × Bool))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := name, type := Bool }]).toType Out)
    (input : In) :
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.select (bool_implication_case_when_rowExpr name
          (Expr.compose e bool_implication_case_whenBuiltin)))
        Pipeline.nil) +++ post) input =
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.select (bool_implication_case_when_rowExpr name
          (Expr.compose e bool_implication_case_whenUdf)))
        Pipeline.nil) +++ post) input := by
  exact pipeline_context_swap_one
    (DFOp_select_equiv_of_funext
      (bool_implication_case_when_rowExprEq name e)) pre post input

theorem bool_implication_case_when_orderBy
    {RowSchema : Schema} {In Out : Type} (ascending : Bool)
    (e : Expr (Row RowSchema) (Option Bool × Bool))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose e bool_implication_case_whenBuiltin) ascending])
        Pipeline.nil) +++ post) input =
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose e bool_implication_case_whenUdf) ascending])
        Pipeline.nil) +++ post) input := by
  apply pipeline_context_swap_one
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr,
    bool_implication_case_when_compEq e]

theorem bool_implication_case_when_groupBy
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    [DecidableEq (Row [{ name := name, type := Bool }])]
    (e : Expr (Row RowSchema) (Option Bool × Bool))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := name, type := Bool }] RowSchema).toType
      Out)
    (input : In) :
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.groupBy (bool_implication_case_when_rowExpr name
          (Expr.compose e bool_implication_case_whenBuiltin)))
        Pipeline.nil) +++ post) input =
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.groupBy (bool_implication_case_when_rowExpr name
          (Expr.compose e bool_implication_case_whenUdf)))
        Pipeline.nil) +++ post) input := by
  exact pipeline_context_swap_one
    (DFOp_groupBy_equiv_of_funext
      (bool_implication_case_when_rowExprEq name e)) pre post input

theorem bool_implication_case_when_dropDuplicates
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    [DecidableEq (Row [{ name := name, type := Bool }])]
    (e : Expr (Row RowSchema) (Option Bool × Bool))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (bool_implication_case_when_rowExpr name
          (Expr.compose e bool_implication_case_whenBuiltin)))
        Pipeline.nil) +++ post) input =
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (bool_implication_case_when_rowExpr name
          (Expr.compose e bool_implication_case_whenUdf)))
        Pipeline.nil) +++ post) input := by
  exact pipeline_context_swap_one
    (DFOp_dropDuplicates_equiv_of_funext
      (bool_implication_case_when_rowExprEq name e)) pre post input

end LeanDBProof
