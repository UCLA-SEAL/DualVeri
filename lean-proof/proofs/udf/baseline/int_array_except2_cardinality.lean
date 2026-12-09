import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

noncomputable def int_array_except2_cardinalityLeftArray :
    Expr Int (List (Option Int)) :=
  Expr.consArr Expr.id (Expr.consArr Expr.id Expr.nilArr)

noncomputable def int_array_except2_cardinalityRightArray :
    Expr Int (List (Option Int)) :=
  Expr.consArr Expr.id (Expr.consArr Expr.id Expr.nilArr)

noncomputable def int_array_except2_cardinalityBuiltin : Expr Int Int :=
  Expr.compose
    (Expr.arrayExcept int_array_except2_cardinalityLeftArray
      int_array_except2_cardinalityRightArray)
    (Expr.compose Expr.size Expr.cast)

def int_array_except2_cardinalityUdfFun (x : Int) : Option Int :=
  let values := [x, x]
  let excluded := [x, x]
  some (((values.zipIdx.filter fun vi =>
    let v := vi.1
    let i := vi.2
    !(values.take i).contains v && !(excluded.contains v))).length)

noncomputable def int_array_except2_cardinalityUdf : Expr Int Int :=
  Expr.udf "int_array_except2_cardinality"
    int_array_except2_cardinalityUdfFun

theorem int_array_except2_cardinalityUdfFun_eq (x : Int) :
    int_array_except2_cardinalityUdfFun x = some 0 := by
  simp [int_array_except2_cardinalityUdfFun]

theorem int_array_except2_cardinality_funcEq (x : Int) :
    runExpr int_array_except2_cardinalityBuiltin x =
      runExpr int_array_except2_cardinalityUdf x := by
  simp [int_array_except2_cardinalityBuiltin,
    int_array_except2_cardinalityLeftArray,
    int_array_except2_cardinalityRightArray,
    int_array_except2_cardinalityUdf, runExpr,
    int_array_except2_cardinalityUdfFun_eq]
  rfl

theorem int_array_except2_cardinality_comp_funcEq
    {RowSchema : Schema} (base : Expr (Row RowSchema) Int)
    (row : Row RowSchema) :
    runExpr (Expr.compose base int_array_except2_cardinalityBuiltin) row =
      runExpr (Expr.compose base int_array_except2_cardinalityUdf) row := by
  simp [runExpr]
  cases hbase : runExpr base row with
  | none => simp [hbase]
  | some x => simp [hbase, int_array_except2_cardinality_funcEq x]

theorem pipeline_context_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    {op opAlt : DFOp InputKind OutputKind} (h : op ≈ opAlt)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt post) input := by
  rw [runPipeline_append, runPipeline_append]
  simp [runPipeline]
  exact congrArg (runPipeline post) (h (runPipeline pre input))

theorem int_array_except2_cardinality_withColumnUpdate_pipeline
    {RowSchema : Schema} (name : ColName) {OldType : Type}
    [FindCol RowSchema name OldType] {In Out : Type}
    (base : Expr (Row RowSchema) Int)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt (FindCol.proof
        (RowSchema := RowSchema) (name := name) (ColType := OldType))
        Int)).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (Expr.compose base int_array_except2_cardinalityBuiltin)) post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (Expr.compose base int_array_except2_cardinalityUdf)) post)
        input := by
  apply pipeline_context_of_DFOp_equiv pre post
  apply DFOp_withColumnUpdate_equiv_of_funext
  intro row
  exact int_array_except2_cardinality_comp_funcEq base row

theorem int_array_except2_cardinality_withColumnAdd_pipeline
    {RowSchema : Schema} (name : ColName) {In Out : Type}
    (base : Expr (Row RowSchema) Int)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := name, type := Int }])).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (Expr.compose base int_array_except2_cardinalityBuiltin)) post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (Expr.compose base int_array_except2_cardinalityUdf)) post)
        input := by
  apply pipeline_context_of_DFOp_equiv pre post
  apply DFOp_withColumnAdd_equiv_of_funext
  intro row
  exact int_array_except2_cardinality_comp_funcEq base row

noncomputable def int_array_except2_cardinalityRowExpr
    {RowSchema : Schema} (outName : ColName)
    (base : Expr (Row RowSchema) Int) (scalar : Expr Int Int) :
    Expr (Row RowSchema) (Row [{ name := outName, type := Int }]) :=
  Expr.consRow outName (Expr.compose base scalar) Expr.nilRow

theorem int_array_except2_cardinality_row_funcEq
    {RowSchema : Schema} (outName : ColName)
    (base : Expr (Row RowSchema) Int) (row : Row RowSchema) :
    runExpr
        (int_array_except2_cardinalityRowExpr outName base
          int_array_except2_cardinalityBuiltin) row =
      runExpr
        (int_array_except2_cardinalityRowExpr outName base
          int_array_except2_cardinalityUdf) row := by
  simp [int_array_except2_cardinalityRowExpr, runExpr]
  cases hbase : runExpr base row with
  | none => simp [hbase]
  | some x => simp [hbase, int_array_except2_cardinality_funcEq x]

theorem int_array_except2_cardinality_select_pipeline
    {RowSchema : Schema} (outName : ColName) {In Out : Type}
    (base : Expr (Row RowSchema) Int)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := outName, type := Int }]).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (int_array_except2_cardinalityRowExpr outName base
              int_array_except2_cardinalityBuiltin)) post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (int_array_except2_cardinalityRowExpr outName base
              int_array_except2_cardinalityUdf)) post)
        input := by
  apply pipeline_context_of_DFOp_equiv pre post
  apply DFOp_select_equiv_of_funext
  intro row
  exact int_array_except2_cardinality_row_funcEq outName base row

theorem int_array_except2_cardinality_groupBy_pipeline
    {RowSchema : Schema} (keyName : ColName) {In Out : Type}
    (base : Expr (Row RowSchema) Int)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := keyName, type := Int }] RowSchema).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (int_array_except2_cardinalityRowExpr keyName base
              int_array_except2_cardinalityBuiltin)) post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (int_array_except2_cardinalityRowExpr keyName base
              int_array_except2_cardinalityUdf)) post)
        input := by
  apply pipeline_context_of_DFOp_equiv pre post
  apply DFOp_groupBy_equiv_of_funext
  intro row
  exact int_array_except2_cardinality_row_funcEq keyName base row

theorem int_array_except2_cardinality_orderBy_pipeline
    {RowSchema : Schema} {In Out : Type}
    (base : Expr (Row RowSchema) Int)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (Expr.compose base int_array_except2_cardinalityBuiltin) true])
          post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (Expr.compose base int_array_except2_cardinalityUdf) true])
          post)
        input := by
  apply pipeline_context_of_DFOp_equiv pre post
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr,
    int_array_except2_cardinality_comp_funcEq]

theorem int_array_except2_cardinality_dropDuplicates_pipeline
    {RowSchema : Schema} (keyName : ColName) {In Out : Type}
    (base : Expr (Row RowSchema) Int)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (int_array_except2_cardinalityRowExpr keyName base
              int_array_except2_cardinalityBuiltin)) post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (int_array_except2_cardinalityRowExpr keyName base
              int_array_except2_cardinalityUdf)) post)
        input := by
  apply pipeline_context_of_DFOp_equiv pre post
  apply DFOp_dropDuplicates_equiv_of_funext
  intro row
  exact int_array_except2_cardinality_row_funcEq keyName base row

end LeanDBProof
