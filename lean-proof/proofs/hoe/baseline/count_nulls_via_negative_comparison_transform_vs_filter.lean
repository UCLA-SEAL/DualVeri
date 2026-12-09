import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

set_option linter.flexible false

namespace LeanDBProof

open Expr

def count_nulls_via_negative_comparison_transform_vs_filterLhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.filter
      (Expr.transform
        (Expr.id : Expr (List (Option Int)) (List (Option Int)))
        (Expr.when
          (Expr.isNull : Expr (Option Int) Bool)
          (Expr.null : Expr (Option Int) Bool)
          (Expr.lt
            (Expr.id : Expr (Option Int) (Option Int))
            (Expr.lit (some (0 : Int))))))
      (Expr.isNull : Expr (Option Bool) Bool))
    (Expr.size : Expr (List (Option Bool)) Nat)

def count_nulls_via_negative_comparison_transform_vs_filterRhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.filter
      (Expr.id : Expr (List (Option Int)) (List (Option Int)))
      (Expr.isNull : Expr (Option Int) Bool))
    (Expr.size : Expr (List (Option Int)) Nat)

theorem count_nulls_via_negative_comparison_transform_vs_filter_funcEq :
    count_nulls_via_negative_comparison_transform_vs_filterLhs ≃
      count_nulls_via_negative_comparison_transform_vs_filterRhs := by
  intro xs
  induction xs with
  | nil =>
      simp [count_nulls_via_negative_comparison_transform_vs_filterLhs,
        count_nulls_via_negative_comparison_transform_vs_filterRhs, runExpr]
  | cons x xs ih =>
      simp [count_nulls_via_negative_comparison_transform_vs_filterLhs,
        count_nulls_via_negative_comparison_transform_vs_filterRhs, runExpr] at ih
      cases x <;>
        simp [count_nulls_via_negative_comparison_transform_vs_filterLhs,
          count_nulls_via_negative_comparison_transform_vs_filterRhs, runExpr, ih]

theorem count_nulls_via_negative_comparison_transform_vs_filter_compEq
    {RowSchema : Schema}
    (arr : Expr (Row RowSchema) (List (Option Int))) :
    Expr.compose arr
        count_nulls_via_negative_comparison_transform_vs_filterLhs ≃
      Expr.compose arr
        count_nulls_via_negative_comparison_transform_vs_filterRhs := by
  intro row
  simp only [runExpr]
  cases runExpr arr row with
  | none => simp
  | some xs =>
      simp [count_nulls_via_negative_comparison_transform_vs_filter_funcEq xs]

theorem count_nulls_via_negative_comparison_transform_vs_filter_rowEq
    {RowSchema : Schema} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int))) :
    (Expr.consRow name
        (Expr.compose arr
          count_nulls_via_negative_comparison_transform_vs_filterLhs)
        Expr.nilRow : Expr (Row RowSchema)
          (Row [{ name := name, type := Nat }])) ≃
      Expr.consRow name
        (Expr.compose arr
          count_nulls_via_negative_comparison_transform_vs_filterRhs)
        Expr.nilRow := by
  intro row
  simp [runExpr]
  have h :=
    count_nulls_via_negative_comparison_transform_vs_filter_compEq arr row
  simp only [runExpr] at h
  rw [h]

theorem pipeline_swap_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    {op opAlt : DFOp InputKind OutputKind} (opEq : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp op Pipeline.nil +++ post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt Pipeline.nil +++ post)
        input := by
  rw [runPipeline_append pre, runPipeline_append pre]
  rw [runPipeline_append (Pipeline.consOp op Pipeline.nil) post]
  rw [runPipeline_append (Pipeline.consOp opAlt Pipeline.nil) post]
  simp only [runPipeline]
  rw [opEq (runPipeline pre input)]

theorem count_nulls_via_negative_comparison_transform_vs_filter_withColumnUpdate
    {RowSchema : Schema} {In Out : Type} (name : ColName) {old : Type}
    [finder : FindCol RowSchema name old]
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database (Schema.replaceAt finder.proof Nat)) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (Expr.compose arr
              count_nulls_via_negative_comparison_transform_vs_filterLhs))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (Expr.compose arr
              count_nulls_via_negative_comparison_transform_vs_filterRhs))
          Pipeline.nil +++ post) input := by
  have opEq :
      (DFOp.withColumnUpdate name
          (Expr.compose arr
            count_nulls_via_negative_comparison_transform_vs_filterLhs) :
        DFOp (.flat RowSchema) (.flat (Schema.replaceAt finder.proof Nat))) ≈
        DFOp.withColumnUpdate name
          (Expr.compose arr
            count_nulls_via_negative_comparison_transform_vs_filterRhs) := by
    apply DFOp_withColumnUpdate_equiv_of_funext
    exact count_nulls_via_negative_comparison_transform_vs_filter_compEq arr
  exact pipeline_swap_of_DFOp_equiv opEq pre post input

theorem count_nulls_via_negative_comparison_transform_vs_filter_withColumnAdd
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database (RowSchema ⊕ [{ name := name, type := Nat }])) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (Expr.compose arr
              count_nulls_via_negative_comparison_transform_vs_filterLhs))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (Expr.compose arr
              count_nulls_via_negative_comparison_transform_vs_filterRhs))
          Pipeline.nil +++ post) input := by
  have opEq :
      (DFOp.withColumnAdd name
          (Expr.compose arr
            count_nulls_via_negative_comparison_transform_vs_filterLhs) :
        DFOp (.flat RowSchema)
          (.flat (RowSchema ⊕ [{ name := name, type := Nat }]))) ≈
        DFOp.withColumnAdd name
          (Expr.compose arr
            count_nulls_via_negative_comparison_transform_vs_filterRhs) := by
    apply DFOp_withColumnAdd_equiv_of_funext
    exact count_nulls_via_negative_comparison_transform_vs_filter_compEq arr
  exact pipeline_swap_of_DFOp_equiv opEq pre post input

theorem count_nulls_via_negative_comparison_transform_vs_filter_select
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database [{ name := name, type := Nat }]) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (Expr.consRow name
              (Expr.compose arr
                count_nulls_via_negative_comparison_transform_vs_filterLhs)
              Expr.nilRow))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (Expr.consRow name
              (Expr.compose arr
                count_nulls_via_negative_comparison_transform_vs_filterRhs)
              Expr.nilRow))
          Pipeline.nil +++ post) input := by
  have opEq :
      (DFOp.select
          (Expr.consRow name
            (Expr.compose arr
              count_nulls_via_negative_comparison_transform_vs_filterLhs)
            Expr.nilRow) :
        DFOp (.flat RowSchema) (.flat [{ name := name, type := Nat }])) ≈
        DFOp.select
          (Expr.consRow name
            (Expr.compose arr
              count_nulls_via_negative_comparison_transform_vs_filterRhs)
            Expr.nilRow) := by
    apply DFOp_select_equiv_of_funext
    exact count_nulls_via_negative_comparison_transform_vs_filter_rowEq name arr
  exact pipeline_swap_of_DFOp_equiv opEq pre post input

theorem count_nulls_via_negative_comparison_transform_vs_filter_orderBy
    {RowSchema : Schema} {In Out : Type} (ascending : Bool)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (Expr.compose arr
                count_nulls_via_negative_comparison_transform_vs_filterLhs)
              ascending])
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (Expr.compose arr
                count_nulls_via_negative_comparison_transform_vs_filterRhs)
              ascending])
          Pipeline.nil +++ post) input := by
  have opEq :
      (DFOp.orderBy
          [SortKey.byExpr
            (Expr.compose arr
              count_nulls_via_negative_comparison_transform_vs_filterLhs)
            ascending] : DFOp (.flat RowSchema) (.flat RowSchema)) ≈
        DFOp.orderBy
          [SortKey.byExpr
            (Expr.compose arr
              count_nulls_via_negative_comparison_transform_vs_filterRhs)
            ascending] := by
    apply DFOp_orderBy_equiv_of_funext
    intro r1 r2
    simp [SortKey.lexCompare, SortKey.byExpr, runExpr]
    have h1 :=
      count_nulls_via_negative_comparison_transform_vs_filter_compEq arr r1
    have h2 :=
      count_nulls_via_negative_comparison_transform_vs_filter_compEq arr r2
    simp only [runExpr] at h1 h2
    rw [h1, h2]
  exact pipeline_swap_of_DFOp_equiv opEq pre post input

theorem count_nulls_via_negative_comparison_transform_vs_filter_groupBy
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (GroupedDatabase [{ name := name, type := Nat }] RowSchema) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow name
              (Expr.compose arr
                count_nulls_via_negative_comparison_transform_vs_filterLhs)
              Expr.nilRow))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow name
              (Expr.compose arr
                count_nulls_via_negative_comparison_transform_vs_filterRhs)
              Expr.nilRow))
          Pipeline.nil +++ post) input := by
  have opEq :
      (DFOp.groupBy
          (Expr.consRow name
            (Expr.compose arr
              count_nulls_via_negative_comparison_transform_vs_filterLhs)
            Expr.nilRow) :
        DFOp (.flat RowSchema)
          (.grouped [{ name := name, type := Nat }] RowSchema)) ≈
        DFOp.groupBy
          (Expr.consRow name
            (Expr.compose arr
              count_nulls_via_negative_comparison_transform_vs_filterRhs)
            Expr.nilRow) := by
    apply DFOp_groupBy_equiv_of_funext
    exact count_nulls_via_negative_comparison_transform_vs_filter_rowEq name arr
  exact pipeline_swap_of_DFOp_equiv opEq pre post input

theorem count_nulls_via_negative_comparison_transform_vs_filter_dropDuplicates
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow name
              (Expr.compose arr
                count_nulls_via_negative_comparison_transform_vs_filterLhs)
              Expr.nilRow))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow name
              (Expr.compose arr
                count_nulls_via_negative_comparison_transform_vs_filterRhs)
              Expr.nilRow))
          Pipeline.nil +++ post) input := by
  have opEq :
      (DFOp.dropDuplicates
          (Expr.consRow name
            (Expr.compose arr
              count_nulls_via_negative_comparison_transform_vs_filterLhs)
            Expr.nilRow) :
        DFOp (.flat RowSchema) (.flat RowSchema)) ≈
        DFOp.dropDuplicates
          (Expr.consRow name
            (Expr.compose arr
              count_nulls_via_negative_comparison_transform_vs_filterRhs)
            Expr.nilRow) := by
    apply DFOp_dropDuplicates_equiv_of_funext
    exact count_nulls_via_negative_comparison_transform_vs_filter_rowEq name arr
  exact pipeline_swap_of_DFOp_equiv opEq pre post input

end LeanDBProof
