import LeanDBProof.Basic
import LeanDBProof.Lemma

namespace LeanDBProof

abbrev IntAnyEven3Schema : Schema :=
  [ { name := "a", type := Int }
  , { name := "b", type := Int }
  , { name := "c", type := Int } ]

abbrev IntAnyEven3KeySchema : Schema :=
  [ { name := "any_even", type := Bool } ]

def intAnyEven3ARef : ColumnRef IntAnyEven3Schema "a" Int :=
  ColumnRef.head

def intAnyEven3BRef : ColumnRef IntAnyEven3Schema "b" Int :=
  ColumnRef.tail ColumnRef.head

def intAnyEven3CRef : ColumnRef IntAnyEven3Schema "c" Int :=
  ColumnRef.tail (ColumnRef.tail ColumnRef.head)

noncomputable def int_any_even3_null_aware_existsBuiltin :
    Expr Int Bool :=
  Expr.eq (Expr.mod Expr.id (Expr.lit (2 : Int))) (Expr.lit (0 : Int))

noncomputable def intAnyEven3EvenCol {name : ColName}
    (ref : ColumnRef IntAnyEven3Schema name Int) :
    Expr (Row IntAnyEven3Schema) Bool :=
  Expr.eq (Expr.mod (Expr.col ref) (Expr.lit (2 : Int))) (Expr.lit (0 : Int))

noncomputable def intAnyEven3Known
    (e : Expr (Row IntAnyEven3Schema) Bool) :
    Expr (Row IntAnyEven3Schema) Bool :=
  Expr.eq (Expr.coalesce e (Expr.lit true))
    (Expr.coalesce e (Expr.lit false))

noncomputable def intAnyEven3Array :
    Expr (Row IntAnyEven3Schema) (List (Option Int)) :=
  Expr.consArr (Expr.col intAnyEven3ARef)
    (Expr.consArr (Expr.col intAnyEven3BRef)
      (Expr.consArr (Expr.col intAnyEven3CRef) Expr.nilArr))

noncomputable def intAnyEven3AnyTrue :
    Expr (Row IntAnyEven3Schema) Bool :=
  Expr.exists (Expr.arrayCompact intAnyEven3Array)
    int_any_even3_null_aware_existsBuiltin

noncomputable def intAnyEven3AllKnown :
    Expr (Row IntAnyEven3Schema) Bool :=
  Expr.and
    (Expr.and
      (intAnyEven3Known (intAnyEven3EvenCol intAnyEven3ARef))
      (intAnyEven3Known (intAnyEven3EvenCol intAnyEven3BRef)))
    (intAnyEven3Known (intAnyEven3EvenCol intAnyEven3CRef))

noncomputable def intAnyEven3BuiltinRow :
    Expr (Row IntAnyEven3Schema) Bool :=
  Expr.when intAnyEven3AnyTrue (Expr.lit true)
    (Expr.when intAnyEven3AllKnown (Expr.lit false) Expr.null)

def intAnyEven3HasEven (x : Option Int) : Bool :=
  match x with
  | some v => v % 2 == 0
  | none => false

def intAnyEven3UdfFn (x y z : Option Int) : Option Bool :=
  if intAnyEven3HasEven x || intAnyEven3HasEven y || intAnyEven3HasEven z then
    some true
  else if x.isNone || y.isNone || z.isNone then
    none
  else
    some false

noncomputable def int_any_even3_null_aware_existsUdf :
    Expr (Row IntAnyEven3Schema) Bool :=
  Expr.udf "int_any_even3_null_aware_exists" fun row =>
    intAnyEven3UdfFn
      (Row.getCol intAnyEven3ARef row)
      (Row.getCol intAnyEven3BRef row)
      (Row.getCol intAnyEven3CRef row)

theorem int_any_even3_null_aware_exists_funcEq
    (row : Row IntAnyEven3Schema) :
    runExpr intAnyEven3BuiltinRow row =
      runExpr int_any_even3_null_aware_existsUdf row := by
  unfold intAnyEven3BuiltinRow intAnyEven3AnyTrue intAnyEven3Array
  unfold intAnyEven3AllKnown intAnyEven3Known intAnyEven3EvenCol
  unfold int_any_even3_null_aware_existsUdf intAnyEven3UdfFn
  unfold intAnyEven3HasEven
  cases ha : Row.getCol intAnyEven3ARef row <;>
    cases hb : Row.getCol intAnyEven3BRef row <;>
    cases hc : Row.getCol intAnyEven3CRef row <;>
    simp [runExpr, ha, hb, hc,
      int_any_even3_null_aware_existsBuiltin, or_assoc]

noncomputable def intAnyEven3BuiltinKey :
    Expr (Row IntAnyEven3Schema) (Row IntAnyEven3KeySchema) :=
  Expr.consRow "any_even" intAnyEven3BuiltinRow Expr.nilRow

noncomputable def intAnyEven3UdfKey :
    Expr (Row IntAnyEven3Schema) (Row IntAnyEven3KeySchema) :=
  Expr.consRow "any_even" int_any_even3_null_aware_existsUdf Expr.nilRow

lemma intAnyEven3_key_funcEq (row : Row IntAnyEven3Schema) :
    runExpr intAnyEven3BuiltinKey row = runExpr intAnyEven3UdfKey row := by
  simp [intAnyEven3BuiltinKey, intAnyEven3UdfKey, runExpr,
    int_any_even3_null_aware_exists_funcEq]

lemma runPipeline_swap_op {In Out : Type} {ik ok : DataKind}
    {op op' : DFOp ik ok} (h : op ≈ op')
    (pre : Pipeline In ik.toType) (post : Pipeline ok.toType Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp op' post) input := by
  rw [runPipeline_append, runPipeline_append]
  simp [DFOp.equiv] at h
  simp [runPipeline, h]

theorem int_any_even3_null_aware_exists_withColumnUpdate
    {In Out γ : Type} (name : ColName)
    [finder : FindCol IntAnyEven3Schema name γ]
    (pre : Pipeline In (DataKind.flat IntAnyEven3Schema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof Bool)).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate name intAnyEven3BuiltinRow) post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate name int_any_even3_null_aware_existsUdf) post)
      input := by
  apply runPipeline_swap_op
  apply DFOp_withColumnUpdate_equiv_of_funext
  exact int_any_even3_null_aware_exists_funcEq

theorem int_any_even3_null_aware_exists_filter
    {In Out : Type}
    (pre : Pipeline In (DataKind.flat IntAnyEven3Schema).toType)
    (post : Pipeline (DataKind.flat IntAnyEven3Schema).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp (DFOp.filter intAnyEven3BuiltinRow) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.filter int_any_even3_null_aware_existsUdf) post) input := by
  apply runPipeline_swap_op
  apply DFOp_filter_equiv_of_funext
  exact int_any_even3_null_aware_exists_funcEq

theorem int_any_even3_null_aware_exists_withColumnAdd
    {In Out : Type} (name : ColName)
    (pre : Pipeline In (DataKind.flat IntAnyEven3Schema).toType)
    (post : Pipeline
      (DataKind.flat
        (IntAnyEven3Schema ⊕ [{ name := name, type := Bool }])).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name intAnyEven3BuiltinRow) post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name int_any_even3_null_aware_existsUdf) post)
      input := by
  apply runPipeline_swap_op
  apply DFOp_withColumnAdd_equiv_of_funext
  exact int_any_even3_null_aware_exists_funcEq

theorem int_any_even3_null_aware_exists_select
    {In Out : Type}
    (pre : Pipeline In (DataKind.flat IntAnyEven3Schema).toType)
    (post : Pipeline (DataKind.flat IntAnyEven3KeySchema).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp (DFOp.select intAnyEven3BuiltinKey) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp (DFOp.select intAnyEven3UdfKey) post)
      input := by
  apply runPipeline_swap_op
  apply DFOp_select_equiv_of_funext
  exact intAnyEven3_key_funcEq

theorem int_any_even3_null_aware_exists_orderBy
    {In Out : Type}
    (pre : Pipeline In (DataKind.flat IntAnyEven3Schema).toType)
    (post : Pipeline (DataKind.flat IntAnyEven3Schema).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr intAnyEven3BuiltinRow true]) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr int_any_even3_null_aware_existsUdf true]) post)
      input := by
  apply runPipeline_swap_op
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr,
    int_any_even3_null_aware_exists_funcEq]

theorem int_any_even3_null_aware_exists_groupBy
    {In Out : Type}
    (pre : Pipeline In (DataKind.flat IntAnyEven3Schema).toType)
    (post : Pipeline
      (DataKind.grouped IntAnyEven3KeySchema IntAnyEven3Schema).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp (DFOp.groupBy intAnyEven3BuiltinKey) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp (DFOp.groupBy intAnyEven3UdfKey) post)
      input := by
  apply runPipeline_swap_op
  apply DFOp_groupBy_equiv_of_funext
  exact intAnyEven3_key_funcEq

theorem int_any_even3_null_aware_exists_dropDuplicates
    {In Out : Type}
    (pre : Pipeline In (DataKind.flat IntAnyEven3Schema).toType)
    (post : Pipeline (DataKind.flat IntAnyEven3Schema).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates intAnyEven3BuiltinKey) post) input =
    runPipeline
      (pre +++ Pipeline.consOp (DFOp.dropDuplicates intAnyEven3UdfKey) post)
      input := by
  apply runPipeline_swap_op
  apply DFOp_dropDuplicates_equiv_of_funext
  exact intAnyEven3_key_funcEq

end LeanDBProof
