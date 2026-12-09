import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

def secondNonNull3 (x y z : Option Int) : Option Int :=
  match x, y, z with
  | some _, some b, _ => some b
  | some _, none, some c => some c
  | none, some _, some c => some c
  | _, _, _ => none

def int_second_non_null3_by_array_compactBuiltin
    {RowSchema : Schema}
    [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int] :
    Expr (Row RowSchema) (Option Int) :=
  Expr.elementAt
    (Expr.arrayCompact
      (Expr.consArr (Expr.byName "a")
        (Expr.consArr (Expr.byName "b")
          (Expr.consArr (Expr.byName "c") Expr.nilArr))))
    (Expr.sub (Expr.lit (2 : Int)) (Expr.lit (1 : Int)))

def int_second_non_null3_by_array_compactUdf
    {RowSchema : Schema}
    [fa : FindCol RowSchema "a" Int]
    [fb : FindCol RowSchema "b" Int]
    [fc : FindCol RowSchema "c" Int] :
    Expr (Row RowSchema) (Option Int) :=
  Expr.udf "int_second_non_null3_by_array_compact" (fun row =>
    some (secondNonNull3
      (Row.getCol fa.proof row)
      (Row.getCol fb.proof row)
      (Row.getCol fc.proof row)))

theorem int_second_non_null3_by_array_compact_funcEq
    {RowSchema : Schema}
    [fa : FindCol RowSchema "a" Int]
    [fb : FindCol RowSchema "b" Int]
    [fc : FindCol RowSchema "c" Int] :
    ∀ row : Row RowSchema,
      runExpr (int_second_non_null3_by_array_compactBuiltin
        (RowSchema := RowSchema)) row =
      runExpr (int_second_non_null3_by_array_compactUdf
        (RowSchema := RowSchema)) row := by
  intro row
  cases ha : Row.getCol fa.proof row <;>
    cases hb : Row.getCol fb.proof row <;>
    cases hc : Row.getCol fc.proof row <;>
    simp [int_second_non_null3_by_array_compactBuiltin,
      int_second_non_null3_by_array_compactUdf, secondNonNull3,
      Expr.byName, runExpr, ha, hb, hc]

lemma runPipeline_append_consOp_eq_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    {op opAlt : DFOp InputKind OutputKind}
    (h : op ≈ opAlt) (x : In) :
    runPipeline (pre +++ Pipeline.consOp op post) x =
      runPipeline (pre +++ Pipeline.consOp opAlt post) x := by
  rw [runPipeline_append, runPipeline_append]
  change runPipeline post (runDFOp op (runPipeline pre x)) =
    runPipeline post (runDFOp opAlt (runPipeline pre x))
  rw [h]

def int_second_non_null3_by_array_compactRowExpr
    {RowSchema : Schema}
    [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int] (name : ColName)
    (e : Expr (Row RowSchema) (Option Int)) :
    Expr (Row RowSchema) (Row [{ name := name, type := Option Int }]) :=
  Expr.consRow name e Expr.nilRow

theorem int_second_non_null3_by_array_compact_withColumnUpdate
    {RowSchema : Schema} [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int] [FindCol RowSchema "c" Int]
    (name : ColName) {α : Type} [finder : FindCol RowSchema name α]
    {In Out : Type} (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof (Option Int))).toType
      Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate name
        int_second_non_null3_by_array_compactBuiltin) post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate name
        int_second_non_null3_by_array_compactUdf) post) x := by
  apply runPipeline_append_consOp_eq_of_DFOp_equiv
  apply DFOp_withColumnUpdate_equiv_of_funext
  exact int_second_non_null3_by_array_compact_funcEq

theorem int_second_non_null3_by_array_compact_withColumnAdd
    {RowSchema : Schema} [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int] [FindCol RowSchema "c" Int]
    (name : ColName) {In Out : Type}
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := name, type := Option Int }])).toType
      Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd name
        int_second_non_null3_by_array_compactBuiltin) post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd name
        int_second_non_null3_by_array_compactUdf) post) x := by
  apply runPipeline_append_consOp_eq_of_DFOp_equiv
  apply DFOp_withColumnAdd_equiv_of_funext
  exact int_second_non_null3_by_array_compact_funcEq

theorem int_second_non_null3_by_array_compact_select
    {RowSchema : Schema} [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int] [FindCol RowSchema "c" Int]
    (name : ColName) {In Out : Type}
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := name, type := Option Int }]).toType Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select
        (int_second_non_null3_by_array_compactRowExpr name
          int_second_non_null3_by_array_compactBuiltin)) post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select
        (int_second_non_null3_by_array_compactRowExpr name
          int_second_non_null3_by_array_compactUdf)) post) x := by
  apply runPipeline_append_consOp_eq_of_DFOp_equiv
  apply DFOp_select_equiv_of_funext
  intro row
  simp [int_second_non_null3_by_array_compactRowExpr, runExpr,
    int_second_non_null3_by_array_compact_funcEq]

theorem int_second_non_null3_by_array_compact_groupBy
    {RowSchema : Schema} [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int] [FindCol RowSchema "c" Int]
    (name : ColName) {In Out : Type}
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := name, type := Option Int }] RowSchema).toType
      Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy
        (int_second_non_null3_by_array_compactRowExpr name
          int_second_non_null3_by_array_compactBuiltin)) post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy
        (int_second_non_null3_by_array_compactRowExpr name
          int_second_non_null3_by_array_compactUdf)) post) x := by
  apply runPipeline_append_consOp_eq_of_DFOp_equiv
  apply DFOp_groupBy_equiv_of_funext
  intro row
  simp [int_second_non_null3_by_array_compactRowExpr, runExpr,
    int_second_non_null3_by_array_compact_funcEq]

theorem int_second_non_null3_by_array_compact_orderBy
    {RowSchema : Schema} [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int] [FindCol RowSchema "c" Int]
    (ascending : Bool) {In Out : Type}
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr
        int_second_non_null3_by_array_compactBuiltin ascending]) post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr
        int_second_non_null3_by_array_compactUdf ascending]) post) x := by
  apply runPipeline_append_consOp_eq_of_DFOp_equiv
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr,
    int_second_non_null3_by_array_compact_funcEq]

theorem int_second_non_null3_by_array_compact_dropDuplicates
    {RowSchema : Schema} [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int] [FindCol RowSchema "c" Int]
    (name : ColName) {In Out : Type}
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates
        (int_second_non_null3_by_array_compactRowExpr name
          int_second_non_null3_by_array_compactBuiltin)) post) x =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates
        (int_second_non_null3_by_array_compactRowExpr name
          int_second_non_null3_by_array_compactUdf)) post) x := by
  apply runPipeline_append_consOp_eq_of_DFOp_equiv
  apply DFOp_dropDuplicates_equiv_of_funext
  intro row
  simp [int_second_non_null3_by_array_compactRowExpr, runExpr,
    int_second_non_null3_by_array_compact_funcEq]

end LeanDBProof
