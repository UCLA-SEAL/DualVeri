import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def count_positive_filter_vs_indicator_transform_filterLhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.filter Expr.id (Expr.gt Expr.id (Expr.lit (some (0 : Int)))))
    Expr.size

noncomputable def count_positive_filter_vs_indicator_transform_filterRhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.filter
      (Expr.transform Expr.id
        (Expr.when
          (Expr.gt Expr.id (Expr.lit (some (0 : Int))))
          (Expr.lit (1 : Int))
          (Expr.lit (0 : Int))))
      (Expr.eq Expr.id (Expr.lit (some (1 : Int)))))
    Expr.size

theorem count_positive_filter_vs_indicator_transform_filter_funcEq :
    count_positive_filter_vs_indicator_transform_filterLhs ≃
      count_positive_filter_vs_indicator_transform_filterRhs := by
  intro xs
  induction xs with
  | nil => simp [count_positive_filter_vs_indicator_transform_filterLhs,
      count_positive_filter_vs_indicator_transform_filterRhs, runExpr]
  | cons x xs ih =>
      have ih' :
          (List.filter (fun x : Option Int => compare x (some 0) == Ordering.gt)
              xs).length =
            (List.filter (fun x : Option Int => x == some 1)
              (List.map
                (fun x : Option Int =>
                  if compare x (some 0) = Ordering.gt then some 1 else some 0)
                xs)).length := by
        simpa [count_positive_filter_vs_indicator_transform_filterLhs,
          count_positive_filter_vs_indicator_transform_filterRhs, runExpr] using ih
      cases h : compare x (some (0 : Int)) <;>
        simp [count_positive_filter_vs_indicator_transform_filterLhs,
          count_positive_filter_vs_indicator_transform_filterRhs, runExpr, h, ih']

noncomputable def count_positive_filter_vs_indicator_transform_filterLhsOnColumn
    {RowSchema : Schema} {arrName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema) Nat :=
  Expr.compose (Expr.col arrRef)
    count_positive_filter_vs_indicator_transform_filterLhs

noncomputable def count_positive_filter_vs_indicator_transform_filterRhsOnColumn
    {RowSchema : Schema} {arrName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema) Nat :=
  Expr.compose (Expr.col arrRef)
    count_positive_filter_vs_indicator_transform_filterRhs

theorem count_positive_filter_vs_indicator_transform_filter_onColumn_funcEq
    {RowSchema : Schema} {arrName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    count_positive_filter_vs_indicator_transform_filterLhsOnColumn arrRef ≃
      count_positive_filter_vs_indicator_transform_filterRhsOnColumn arrRef := by
  intro row
  simp [count_positive_filter_vs_indicator_transform_filterLhsOnColumn,
    count_positive_filter_vs_indicator_transform_filterRhsOnColumn, runExpr]
  cases Row.getCol arrRef row with
  | none => rfl
  | some xs => exact count_positive_filter_vs_indicator_transform_filter_funcEq xs

theorem pipeline_context_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    {op opAlt : DFOp InputKind OutputKind} (h : op ≈ opAlt) (input : In) :
    runPipeline ((pre +++ Pipeline.consOp op Pipeline.nil) +++ post) input =
      runPipeline ((pre +++ Pipeline.consOp opAlt Pipeline.nil) +++ post) input := by
  simp only [runPipeline_append]
  change runPipeline post (runDFOp op (runPipeline pre input)) =
    runPipeline post (runDFOp opAlt (runPipeline pre input))
  exact congrArg (runPipeline post) (h (runPipeline pre input))

def count_positive_filter_vs_indicator_transform_filterKeySchema
    (name : ColName) : Schema :=
  [{ name := name, type := Nat }]

noncomputable def count_positive_filter_vs_indicator_transform_filterLhsKey
    {RowSchema : Schema} {arrName : ColName} (keyName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema)
      (Row (count_positive_filter_vs_indicator_transform_filterKeySchema keyName)) :=
  Expr.consRow keyName
    (count_positive_filter_vs_indicator_transform_filterLhsOnColumn arrRef)
    Expr.nilRow

noncomputable def count_positive_filter_vs_indicator_transform_filterRhsKey
    {RowSchema : Schema} {arrName : ColName} (keyName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema)
      (Row (count_positive_filter_vs_indicator_transform_filterKeySchema keyName)) :=
  Expr.consRow keyName
    (count_positive_filter_vs_indicator_transform_filterRhsOnColumn arrRef)
    Expr.nilRow

theorem count_positive_filter_vs_indicator_transform_filter_key_funcEq
    {RowSchema : Schema} {arrName : ColName} (keyName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    count_positive_filter_vs_indicator_transform_filterLhsKey keyName arrRef ≃
      count_positive_filter_vs_indicator_transform_filterRhsKey keyName arrRef := by
  intro row
  simp [count_positive_filter_vs_indicator_transform_filterLhsKey,
    count_positive_filter_vs_indicator_transform_filterRhsKey, runExpr,
    count_positive_filter_vs_indicator_transform_filter_onColumn_funcEq arrRef row]

theorem count_positive_filter_vs_indicator_transform_filter_withColumnUpdate
    {RowSchema : Schema} {arrName updateName : ColName} {Old In Out : Type}
    [finder : FindCol RowSchema updateName Old]
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat (Schema.replaceAt finder.proof Nat)).toType Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate updateName
        (count_positive_filter_vs_indicator_transform_filterLhsOnColumn arrRef))
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate updateName
        (count_positive_filter_vs_indicator_transform_filterRhsOnColumn arrRef))
      Pipeline.nil) +++ post) input := by
  apply pipeline_context_of_DFOp_equiv pre post
  exact DFOp_withColumnUpdate_equiv_of_funext updateName
    (count_positive_filter_vs_indicator_transform_filter_onColumn_funcEq arrRef)

theorem count_positive_filter_vs_indicator_transform_filter_withColumnAdd
    {RowSchema : Schema} {arrName : ColName} (newName : ColName) {In Out : Type}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := newName, type := Nat }])).toType Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.withColumnAdd newName
        (count_positive_filter_vs_indicator_transform_filterLhsOnColumn arrRef))
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.withColumnAdd newName
        (count_positive_filter_vs_indicator_transform_filterRhsOnColumn arrRef))
      Pipeline.nil) +++ post) input := by
  apply pipeline_context_of_DFOp_equiv pre post
  exact DFOp_withColumnAdd_equiv_of_funext newName
    (count_positive_filter_vs_indicator_transform_filter_onColumn_funcEq arrRef)

theorem count_positive_filter_vs_indicator_transform_filter_select
    {RowSchema : Schema} {arrName : ColName} (outName : ColName) {In Out : Type}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (count_positive_filter_vs_indicator_transform_filterKeySchema outName)).toType Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.select
        (count_positive_filter_vs_indicator_transform_filterLhsKey outName arrRef))
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.select
        (count_positive_filter_vs_indicator_transform_filterRhsKey outName arrRef))
      Pipeline.nil) +++ post) input := by
  apply pipeline_context_of_DFOp_equiv pre post
  exact DFOp_select_equiv_of_funext
    (count_positive_filter_vs_indicator_transform_filter_key_funcEq outName arrRef)

theorem count_positive_filter_vs_indicator_transform_filter_orderBy
    {RowSchema : Schema} {arrName : ColName} {In Out : Type}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (ascending : Bool)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.orderBy
        [SortKey.byExpr
          (count_positive_filter_vs_indicator_transform_filterLhsOnColumn arrRef)
          ascending])
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.orderBy
        [SortKey.byExpr
          (count_positive_filter_vs_indicator_transform_filterRhsOnColumn arrRef)
          ascending])
      Pipeline.nil) +++ post) input := by
  apply pipeline_context_of_DFOp_equiv pre post
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  have h1 := count_positive_filter_vs_indicator_transform_filter_onColumn_funcEq
    arrRef r1
  have h2 := count_positive_filter_vs_indicator_transform_filter_onColumn_funcEq
    arrRef r2
  simp [SortKey.lexCompare, SortKey.byExpr, h1, h2]

theorem count_positive_filter_vs_indicator_transform_filter_groupBy
    {RowSchema : Schema} {arrName : ColName} (keyName : ColName) {In Out : Type}
    [DecidableEq
      (Row (count_positive_filter_vs_indicator_transform_filterKeySchema keyName))]
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped
        (count_positive_filter_vs_indicator_transform_filterKeySchema keyName)
        RowSchema).toType Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.groupBy
        (count_positive_filter_vs_indicator_transform_filterLhsKey keyName arrRef))
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.groupBy
        (count_positive_filter_vs_indicator_transform_filterRhsKey keyName arrRef))
      Pipeline.nil) +++ post) input := by
  apply pipeline_context_of_DFOp_equiv pre post
  exact DFOp_groupBy_equiv_of_funext
    (count_positive_filter_vs_indicator_transform_filter_key_funcEq keyName arrRef)

theorem count_positive_filter_vs_indicator_transform_filter_dropDuplicates
    {RowSchema : Schema} {arrName : ColName} (keyName : ColName) {In Out : Type}
    [DecidableEq
      (Row (count_positive_filter_vs_indicator_transform_filterKeySchema keyName))]
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.dropDuplicates
        (count_positive_filter_vs_indicator_transform_filterLhsKey keyName arrRef))
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.dropDuplicates
        (count_positive_filter_vs_indicator_transform_filterRhsKey keyName arrRef))
      Pipeline.nil) +++ post) input := by
  apply pipeline_context_of_DFOp_equiv pre post
  exact DFOp_dropDuplicates_equiv_of_funext
    (count_positive_filter_vs_indicator_transform_filter_key_funcEq keyName arrRef)
