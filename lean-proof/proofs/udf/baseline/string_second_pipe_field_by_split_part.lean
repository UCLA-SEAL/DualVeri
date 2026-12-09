import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def string_second_pipe_field_by_split_partBuiltin :
    Expr String String :=
  Expr.when
    (Expr.contains Expr.id (Expr.lit "|"))
    (Expr.arrayJoin
      (Expr.transform
        (Expr.slice
          (Expr.split Expr.id (Expr.lit "|"))
          (Expr.lit 1)
          (Expr.lit 1))
        Expr.id)
      ""
      none)
    (Expr.lit "")

def string_second_pipe_field_by_split_partUdfFun (x : String) : Option String :=
  some (if x.contains "|" then (x.splitOn "|").getD 1 "" else "")

noncomputable def string_second_pipe_field_by_split_partUdf :
    Expr String String :=
  Expr.udf "string_second_pipe_field_by_split_part"
    string_second_pipe_field_by_split_partUdfFun

lemma string_second_pipe_field_by_split_part_list_second_join
    (l : List String) :
    "".intercalate
        (List.filterMap
          (fun o : Option String =>
            match o with
            | some s => some s
            | none => none)
          (List.take 1 (List.map (fun s => some s) l).tail)) =
      l[1]?.getD "" := by
  cases l with
  | nil => simp
  | cons a t =>
      cases t with
      | nil => simp
      | cons b u => simp

theorem string_second_pipe_field_by_split_part_funcEq (x : String) :
    runExpr string_second_pipe_field_by_split_partBuiltin x =
      runExpr string_second_pipe_field_by_split_partUdf x := by
  unfold string_second_pipe_field_by_split_partBuiltin
  unfold string_second_pipe_field_by_split_partUdf
  unfold string_second_pipe_field_by_split_partUdfFun
  by_cases h : x.contains "|"
  · simp [runExpr, h]
    exact string_second_pipe_field_by_split_part_list_second_join (x.splitOn "|")
  · simp [runExpr, h]

noncomputable def string_second_pipe_field_by_split_partBuiltinOn
    {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name String] : Expr (Row RowSchema) String :=
  Expr.compose (Expr.byName name) string_second_pipe_field_by_split_partBuiltin

noncomputable def string_second_pipe_field_by_split_partUdfOn
    {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name String] : Expr (Row RowSchema) String :=
  Expr.compose (Expr.byName name) string_second_pipe_field_by_split_partUdf

theorem string_second_pipe_field_by_split_part_liftedEq
    {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name String] (row : Row RowSchema) :
    runExpr (string_second_pipe_field_by_split_partBuiltinOn name) row =
      runExpr (string_second_pipe_field_by_split_partUdfOn name) row := by
  unfold string_second_pipe_field_by_split_partBuiltinOn
  unfold string_second_pipe_field_by_split_partUdfOn
  simp [runExpr, string_second_pipe_field_by_split_part_funcEq]

noncomputable def string_second_pipe_field_by_split_partRowExpr
    {RowSchema : Schema} (name outName : ColName)
    [FindCol RowSchema name String] (e : Expr (Row RowSchema) String) :
    Expr (Row RowSchema) (Row [{ name := outName, type := String }]) :=
  Expr.consRow outName e Expr.nilRow

lemma string_second_pipe_field_by_split_part_rowExprEq
    {RowSchema : Schema} (name outName : ColName)
    [FindCol RowSchema name String] (row : Row RowSchema) :
    runExpr
        (string_second_pipe_field_by_split_partRowExpr name outName
          (string_second_pipe_field_by_split_partBuiltinOn name)) row =
      runExpr
        (string_second_pipe_field_by_split_partRowExpr name outName
          (string_second_pipe_field_by_split_partUdfOn name)) row := by
  unfold string_second_pipe_field_by_split_partRowExpr
  simp [runExpr, string_second_pipe_field_by_split_part_liftedEq]

theorem pipeline_swap_of_DFOp_equiv {In Out : Type}
    {InputKind OutputKind : DataKind} {op opAlt : DFOp InputKind OutputKind}
    (h : op ≈ opAlt) (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp op Pipeline.nil +++ post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt Pipeline.nil +++ post) input := by
  rw [runPipeline_append, runPipeline_append]
  rw [runPipeline_append, runPipeline_append]
  exact congrArg (runPipeline post) (h (runPipeline pre input))

theorem string_second_pipe_field_by_split_part_withColumnUpdate
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name String]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt (FindCol.proof
        (RowSchema := RowSchema) (name := name) (ColType := String)) String)).toType
      Out) (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (string_second_pipe_field_by_split_partBuiltinOn name))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (string_second_pipe_field_by_split_partUdfOn name))
          Pipeline.nil +++ post) input := by
  apply pipeline_swap_of_DFOp_equiv
  exact DFOp_withColumnUpdate_equiv_of_funext name
    (string_second_pipe_field_by_split_part_liftedEq name)

theorem string_second_pipe_field_by_split_part_withColumnAdd
    {In Out : Type} {RowSchema : Schema} (name outName : ColName)
    [FindCol RowSchema name String]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := outName, type := String }])).toType
      Out) (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd outName
            (string_second_pipe_field_by_split_partBuiltinOn name))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd outName
            (string_second_pipe_field_by_split_partUdfOn name))
          Pipeline.nil +++ post) input := by
  apply pipeline_swap_of_DFOp_equiv
  exact DFOp_withColumnAdd_equiv_of_funext outName
    (string_second_pipe_field_by_split_part_liftedEq name)

theorem string_second_pipe_field_by_split_part_select
    {In Out : Type} {RowSchema : Schema} (name outName : ColName)
    [FindCol RowSchema name String]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := outName, type := String }]).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (string_second_pipe_field_by_split_partRowExpr name outName
              (string_second_pipe_field_by_split_partBuiltinOn name)))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (string_second_pipe_field_by_split_partRowExpr name outName
              (string_second_pipe_field_by_split_partUdfOn name)))
          Pipeline.nil +++ post) input := by
  apply pipeline_swap_of_DFOp_equiv
  exact DFOp_select_equiv_of_funext
    (string_second_pipe_field_by_split_part_rowExprEq name outName)

theorem string_second_pipe_field_by_split_part_groupBy
    {In Out : Type} {RowSchema : Schema} (name outName : ColName)
    [FindCol RowSchema name String]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := outName, type := String }] RowSchema).toType
      Out) (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (string_second_pipe_field_by_split_partRowExpr name outName
              (string_second_pipe_field_by_split_partBuiltinOn name)))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (string_second_pipe_field_by_split_partRowExpr name outName
              (string_second_pipe_field_by_split_partUdfOn name)))
          Pipeline.nil +++ post) input := by
  apply pipeline_swap_of_DFOp_equiv
  exact DFOp_groupBy_equiv_of_funext
    (string_second_pipe_field_by_split_part_rowExprEq name outName)

theorem string_second_pipe_field_by_split_part_orderBy
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name String] (ascending : Bool)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (string_second_pipe_field_by_split_partBuiltinOn name)
              ascending])
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (string_second_pipe_field_by_split_partUdfOn name)
              ascending])
          Pipeline.nil +++ post) input := by
  apply pipeline_swap_of_DFOp_equiv
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  unfold SortKey.lexCompare SortKey.byExpr
  simp [string_second_pipe_field_by_split_part_liftedEq]

theorem string_second_pipe_field_by_split_part_dropDuplicates
    {In Out : Type} {RowSchema : Schema} (name outName : ColName)
    [FindCol RowSchema name String]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (string_second_pipe_field_by_split_partRowExpr name outName
              (string_second_pipe_field_by_split_partBuiltinOn name)))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (string_second_pipe_field_by_split_partRowExpr name outName
              (string_second_pipe_field_by_split_partUdfOn name)))
          Pipeline.nil +++ post) input := by
  apply pipeline_swap_of_DFOp_equiv
  exact DFOp_dropDuplicates_equiv_of_funext
    (string_second_pipe_field_by_split_part_rowExprEq name outName)
