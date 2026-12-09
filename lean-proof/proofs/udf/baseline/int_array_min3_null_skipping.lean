import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

private def int_array_min3_null_skippingMin2 {α : Type}
    (x y : Expr α Int) : Expr α Int :=
  Expr.coalesce (Expr.least x y) (Expr.coalesce x y)

def int_array_min3_null_skippingBuiltin {α : Type}
    (x y z : Expr α Int) : Expr α Int :=
  int_array_min3_null_skippingMin2
    (int_array_min3_null_skippingMin2 x y) z

def int_array_min3_null_skippingUdfFun
    (x y z : Option Int) : Option Int :=
  match x, y, z with
  | none, none, none => none
  | some a, none, none => some a
  | none, some b, none => some b
  | none, none, some c => some c
  | some a, some b, none => some (min a b)
  | some a, none, some c => some (min a c)
  | none, some b, some c => some (min b c)
  | some a, some b, some c => some (min (min a b) c)

def int_array_min3_null_skippingUdf {RowSchema : Schema}
    [ha : FindCol RowSchema "a" Int]
    [hb : FindCol RowSchema "b" Int]
    [hc : FindCol RowSchema "c" Int] : Expr (Row RowSchema) Int :=
  Expr.udf "int_array_min3_null_skipping" fun row =>
    int_array_min3_null_skippingUdfFun
      (Row.getCol ha.proof row)
      (Row.getCol hb.proof row)
      (Row.getCol hc.proof row)

def int_array_min3_null_skippingRowBuiltin {RowSchema : Schema}
    [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int] : Expr (Row RowSchema) Int :=
  int_array_min3_null_skippingBuiltin
    (Expr.byName "a") (Expr.byName "b") (Expr.byName "c")

theorem int_array_min3_null_skipping_funcEq {RowSchema : Schema}
    [ha : FindCol RowSchema "a" Int]
    [hb : FindCol RowSchema "b" Int]
    [hc : FindCol RowSchema "c" Int] :
    ∀ row,
      runExpr (int_array_min3_null_skippingRowBuiltin :
        Expr (Row RowSchema) Int) row =
      runExpr (int_array_min3_null_skippingUdf :
        Expr (Row RowSchema) Int) row := by
  intro row
  unfold int_array_min3_null_skippingRowBuiltin
  unfold int_array_min3_null_skippingBuiltin
  unfold int_array_min3_null_skippingMin2
  unfold int_array_min3_null_skippingUdf
  unfold int_array_min3_null_skippingUdfFun
  dsimp [Expr.byName]
  cases hA : Row.getCol ha.proof row <;>
    cases hB : Row.getCol hb.proof row <;>
    cases hC : Row.getCol hc.proof row <;>
    simp [runExpr, hA, hB, hC]

def int_array_min3_null_skippingSelectBuiltin {RowSchema : Schema}
    [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int] (name : ColName) :
    Expr (Row RowSchema) (Row [{ name := name, type := Int }]) :=
  Expr.consRow name
    (int_array_min3_null_skippingRowBuiltin (RowSchema := RowSchema))
    Expr.nilRow

def int_array_min3_null_skippingSelectUdf {RowSchema : Schema}
    [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int] (name : ColName) :
    Expr (Row RowSchema) (Row [{ name := name, type := Int }]) :=
  Expr.consRow name
    (int_array_min3_null_skippingUdf (RowSchema := RowSchema))
    Expr.nilRow

theorem int_array_min3_null_skipping_selectExprEq {RowSchema : Schema}
    [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int] (name : ColName) :
    ∀ row,
      runExpr (int_array_min3_null_skippingSelectBuiltin
        (RowSchema := RowSchema) name) row =
      runExpr (int_array_min3_null_skippingSelectUdf
        (RowSchema := RowSchema) name) row := by
  intro row
  have h := int_array_min3_null_skipping_funcEq
    (RowSchema := RowSchema) row
  simp [int_array_min3_null_skippingSelectBuiltin,
    int_array_min3_null_skippingSelectUdf, runExpr, h]

theorem int_array_min3_null_skipping_withColumnUpdate_pipeline
    {In Out : Type} {RowSchema : Schema}
    [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int]
    (name : ColName) {Old : Type}
    [finder : FindCol RowSchema name Old]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (Schema.replaceAt finder.proof Int)) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (@DFOp.withColumnUpdate RowSchema name Old Int finder
          int_array_min3_null_skippingRowBuiltin) post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (@DFOp.withColumnUpdate RowSchema name Old Int finder
          int_array_min3_null_skippingUdf) post) input := by
  simp only [runPipeline_append]
  apply congrArg (runPipeline post)
  exact DFOp_withColumnUpdate_equiv_of_funext name
    int_array_min3_null_skipping_funcEq (runPipeline pre input)

theorem int_array_min3_null_skipping_withColumnAdd_pipeline
    {In Out : Type} {RowSchema : Schema}
    [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int]
    (name : ColName)
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (RowSchema ⊕ [{ name := name, type := Int }])) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name
          (int_array_min3_null_skippingRowBuiltin
            (RowSchema := RowSchema))) post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name
          (int_array_min3_null_skippingUdf
            (RowSchema := RowSchema))) post) input := by
  simp only [runPipeline_append]
  apply congrArg (runPipeline post)
  exact DFOp_withColumnAdd_equiv_of_funext name
    int_array_min3_null_skipping_funcEq (runPipeline pre input)

theorem int_array_min3_null_skipping_select_pipeline
    {In Out : Type} {RowSchema : Schema}
    [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int]
    (name : ColName)
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database [{ name := name, type := Int }]) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select (int_array_min3_null_skippingSelectBuiltin
          (RowSchema := RowSchema) name)) post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select (int_array_min3_null_skippingSelectUdf
          (RowSchema := RowSchema) name)) post) input := by
  simp only [runPipeline_append]
  apply congrArg (runPipeline post)
  exact DFOp_select_equiv_of_funext
    (int_array_min3_null_skipping_selectExprEq name) (runPipeline pre input)

theorem int_array_min3_null_skipping_orderBy_pipeline
    {In Out : Type} {RowSchema : Schema}
    [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int]
    (ascending : Bool)
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (int_array_min3_null_skippingRowBuiltin
              (RowSchema := RowSchema)) ascending]) post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (int_array_min3_null_skippingUdf
              (RowSchema := RowSchema)) ascending]) post) input := by
  simp only [runPipeline_append]
  apply congrArg (runPipeline post)
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr,
    int_array_min3_null_skipping_funcEq]

theorem int_array_min3_null_skipping_groupBy_pipeline
    {In Out : Type} {RowSchema : Schema}
    [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int]
    (name : ColName)
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (GroupedDatabase [{ name := name, type := Int }] RowSchema) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy (int_array_min3_null_skippingSelectBuiltin
          (RowSchema := RowSchema) name)) post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy (int_array_min3_null_skippingSelectUdf
          (RowSchema := RowSchema) name)) post) input := by
  simp only [runPipeline_append]
  apply congrArg (runPipeline post)
  exact DFOp_groupBy_equiv_of_funext
    (int_array_min3_null_skipping_selectExprEq name) (runPipeline pre input)

theorem int_array_min3_null_skipping_dropDuplicates_pipeline
    {In Out : Type} {RowSchema : Schema}
    [FindCol RowSchema "a" Int]
    [FindCol RowSchema "b" Int]
    [FindCol RowSchema "c" Int]
    (name : ColName)
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (int_array_min3_null_skippingSelectBuiltin
            (RowSchema := RowSchema) name)) post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (int_array_min3_null_skippingSelectUdf
            (RowSchema := RowSchema) name)) post) input := by
  simp only [runPipeline_append]
  apply congrArg (runPipeline post)
  exact DFOp_dropDuplicates_equiv_of_funext
    (int_array_min3_null_skipping_selectExprEq name) (runPipeline pre input)

end LeanDBProof
