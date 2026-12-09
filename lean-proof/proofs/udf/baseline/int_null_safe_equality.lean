import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def int_null_safe_equalityBuiltin : Expr Int Bool :=
  Expr.eq (Expr.id : Expr Int Int) (Expr.id : Expr Int Int)

noncomputable def int_null_safe_equalityUdf : Expr Int Bool :=
  Expr.udf "int_null_safe_equality" (fun x : Int =>
    some (if false && false then true else
      if false || false then false else x == x))

theorem int_null_safe_equality_funcEq (x : Int) :
    runExpr int_null_safe_equalityBuiltin x =
      runExpr int_null_safe_equalityUdf x := by
  unfold int_null_safe_equalityBuiltin int_null_safe_equalityUdf
  rfl

theorem int_null_safe_equality_composeEq {α : Type}
    (arg : Expr α Int) (x : α) :
    runExpr (Expr.compose arg int_null_safe_equalityBuiltin) x =
      runExpr (Expr.compose arg int_null_safe_equalityUdf) x := by
  unfold int_null_safe_equalityBuiltin int_null_safe_equalityUdf
  cases h : runExpr arg x <;> simp [runExpr, h]

noncomputable def int_null_safe_equalityRowExpr
    {α : Type} (name : ColName) (arg : Expr α Int) :
    Expr α (Row [{ name := name, type := Bool }]) :=
  Expr.consRow name (Expr.compose arg int_null_safe_equalityBuiltin)
    Expr.nilRow

noncomputable def int_null_safe_equalityRowUdf
    {α : Type} (name : ColName) (arg : Expr α Int) :
    Expr α (Row [{ name := name, type := Bool }]) :=
  Expr.consRow name (Expr.compose arg int_null_safe_equalityUdf)
    Expr.nilRow

theorem int_null_safe_equality_rowExprEq {α : Type}
    (name : ColName) (arg : Expr α Int) (x : α) :
    runExpr (int_null_safe_equalityRowExpr name arg) x =
      runExpr (int_null_safe_equalityRowUdf name arg) x := by
  unfold int_null_safe_equalityRowExpr int_null_safe_equalityRowUdf
  unfold int_null_safe_equalityBuiltin int_null_safe_equalityUdf
  cases h : runExpr arg x <;> simp [runExpr, h]

theorem pipeline_swap_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    {op opAlt : DFOp InputKind OutputKind}
    (h : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp op Pipeline.nil +++ post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt Pipeline.nil +++ post)
        input := by
  repeat rw [runPipeline_append]
  exact congrArg (fun y => runPipeline post y) (h (runPipeline pre input))

theorem int_null_safe_equality_withColumnUpdate_pipeline
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    {oldType : Type} [FindCol RowSchema name oldType]
    (arg : Expr (Row RowSchema) Int)
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (Schema.replaceAt (FindCol.proof (name := name)) Bool)) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (Expr.compose arg int_null_safe_equalityBuiltin))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (Expr.compose arg int_null_safe_equalityUdf))
          Pipeline.nil +++ post) input := by
  exact pipeline_swap_of_DFOp_equiv
    (DFOp_withColumnUpdate_equiv_of_funext name
      (fun row => int_null_safe_equality_composeEq arg row))
    pre post input

theorem int_null_safe_equality_filter_pipeline
    {RowSchema : Schema} {In Out : Type}
    (arg : Expr (Row RowSchema) Int)
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.filter (Expr.compose arg int_null_safe_equalityBuiltin))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.filter (Expr.compose arg int_null_safe_equalityUdf))
          Pipeline.nil +++ post) input := by
  exact pipeline_swap_of_DFOp_equiv
    (DFOp_filter_equiv_of_funext
      (fun row => int_null_safe_equality_composeEq arg row))
    pre post input

theorem int_null_safe_equality_withColumnAdd_pipeline
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    (arg : Expr (Row RowSchema) Int)
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (RowSchema ⊕ [{ name := name, type := Bool }])) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (Expr.compose arg int_null_safe_equalityBuiltin))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (Expr.compose arg int_null_safe_equalityUdf))
          Pipeline.nil +++ post) input := by
  exact pipeline_swap_of_DFOp_equiv
    (DFOp_withColumnAdd_equiv_of_funext name
      (fun row => int_null_safe_equality_composeEq arg row))
    pre post input

theorem int_null_safe_equality_select_pipeline
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    (arg : Expr (Row RowSchema) Int)
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database [{ name := name, type := Bool }]) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select (int_null_safe_equalityRowExpr name arg))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select (int_null_safe_equalityRowUdf name arg))
          Pipeline.nil +++ post) input := by
  exact pipeline_swap_of_DFOp_equiv
    (DFOp_select_equiv_of_funext
      (fun row => int_null_safe_equality_rowExprEq name arg row))
    pre post input

theorem int_null_safe_equality_orderBy_pipeline
    {RowSchema : Schema} {In Out : Type}
    (arg : Expr (Row RowSchema) Int)
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (Expr.compose arg int_null_safe_equalityBuiltin) true])
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (Expr.compose arg int_null_safe_equalityUdf) true])
          Pipeline.nil +++ post) input := by
  exact pipeline_swap_of_DFOp_equiv
    (DFOp_orderBy_equiv_of_funext (fun r1 r2 => by
      simp [SortKey.lexCompare, SortKey.byExpr,
        int_null_safe_equality_composeEq arg r1,
        int_null_safe_equality_composeEq arg r2]))
    pre post input

theorem int_null_safe_equality_groupBy_pipeline
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    [DecidableEq (Row [{ name := name, type := Bool }])]
    (arg : Expr (Row RowSchema) Int)
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (GroupedDatabase [{ name := name, type := Bool }] RowSchema) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy (int_null_safe_equalityRowExpr name arg))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy (int_null_safe_equalityRowUdf name arg))
          Pipeline.nil +++ post) input := by
  exact pipeline_swap_of_DFOp_equiv
    (DFOp_groupBy_equiv_of_funext
      (fun row => int_null_safe_equality_rowExprEq name arg row))
    pre post input

theorem int_null_safe_equality_dropDuplicates_pipeline
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    [DecidableEq (Row [{ name := name, type := Bool }])]
    (arg : Expr (Row RowSchema) Int)
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates (int_null_safe_equalityRowExpr name arg))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates (int_null_safe_equalityRowUdf name arg))
          Pipeline.nil +++ post) input := by
  exact pipeline_swap_of_DFOp_equiv
    (DFOp_dropDuplicates_equiv_of_funext
      (fun row => int_null_safe_equality_rowExprEq name arg row))
    pre post input
