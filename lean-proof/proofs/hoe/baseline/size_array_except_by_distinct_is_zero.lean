import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

abbrev size_array_except_by_distinct_is_zeroSchema
    (name : ColName) : Schema :=
  [({ name := name, type := Nat } : Column)]

def size_array_except_by_distinct_is_zeroLhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.arrayExcept Expr.id (Expr.compose Expr.id Expr.arrayDistinct))
    Expr.size

def size_array_except_by_distinct_is_zeroRhs :
    Expr (List (Option Int)) Nat :=
  Expr.lit 0

def size_array_except_by_distinct_is_zeroRowLhs
    {ρ : Type} (name : ColName)
    (arr : Expr ρ (List (Option Int))) :
    Expr ρ (Row (size_array_except_by_distinct_is_zeroSchema name)) :=
  Expr.consRow name
    (Expr.compose arr size_array_except_by_distinct_is_zeroLhs)
    Expr.nilRow

def size_array_except_by_distinct_is_zeroRowRhs
    {ρ : Type} (name : ColName)
    (arr : Expr ρ (List (Option Int))) :
    Expr ρ (Row (size_array_except_by_distinct_is_zeroSchema name)) :=
  Expr.consRow name
    (Expr.compose arr size_array_except_by_distinct_is_zeroRhs)
    Expr.nilRow

theorem size_array_except_by_distinct_is_zero_funcEq :
    size_array_except_by_distinct_is_zeroLhs ≃
      size_array_except_by_distinct_is_zeroRhs := by
  intro xs
  simp [size_array_except_by_distinct_is_zeroLhs,
    size_array_except_by_distinct_is_zeroRhs, runExpr]
  have h : List.filter (fun e => !decide (e ∈ xs)) xs = [] := by
    simp
  simp [h]

theorem size_array_except_by_distinct_is_zero_comp_funcEq
    {ρ : Type} (arr : Expr ρ (List (Option Int))) :
    Expr.compose arr size_array_except_by_distinct_is_zeroLhs ≃
      Expr.compose arr size_array_except_by_distinct_is_zeroRhs := by
  intro r
  simp only [runExpr]
  cases runExpr arr r with
  | none => rfl
  | some xs => exact size_array_except_by_distinct_is_zero_funcEq xs

theorem size_array_except_by_distinct_is_zero_row_funcEq
    {ρ : Type} (name : ColName)
    (arr : Expr ρ (List (Option Int))) :
    size_array_except_by_distinct_is_zeroRowLhs name arr ≃
      size_array_except_by_distinct_is_zeroRowRhs name arr := by
  intro r
  simp [size_array_except_by_distinct_is_zeroRowLhs,
    size_array_except_by_distinct_is_zeroRowRhs, runExpr]
  exact congrArg (fun x => (x, ()))
    (size_array_except_by_distinct_is_zero_comp_funcEq arr r)

theorem size_array_except_by_distinct_is_zero_withColumnUpdate
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    {Old : Type} [finder : FindCol RowSchema name Old]
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database (Schema.replaceAt finder.proof Nat)) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate name
          (Expr.compose arr size_array_except_by_distinct_is_zeroLhs)) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate name
          (Expr.compose arr size_array_except_by_distinct_is_zeroRhs)) post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_withColumnUpdate_equiv_of_funext name
      (size_array_except_by_distinct_is_zero_comp_funcEq arr)) post
    (runPipeline pre input)

theorem size_array_except_by_distinct_is_zero_withColumnAdd
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (RowSchema ⊕ [({ name := name, type := Nat } : Column)])) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name
          (Expr.compose arr size_array_except_by_distinct_is_zeroLhs)) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name
          (Expr.compose arr size_array_except_by_distinct_is_zeroRhs)) post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_withColumnAdd_equiv_of_funext name
      (size_array_except_by_distinct_is_zero_comp_funcEq arr)) post
    (runPipeline pre input)

theorem size_array_except_by_distinct_is_zero_select
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (size_array_except_by_distinct_is_zeroSchema name)) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (size_array_except_by_distinct_is_zeroRowLhs name arr)) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (size_array_except_by_distinct_is_zeroRowRhs name arr)) post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_select_equiv_of_funext
      (size_array_except_by_distinct_is_zero_row_funcEq name arr)) post
    (runPipeline pre input)

theorem size_array_except_by_distinct_is_zero_orderBy
    {In Out : Type} {RowSchema : Schema}
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (ascending : Bool) (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (Expr.compose arr size_array_except_by_distinct_is_zeroLhs)
            ascending]) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (Expr.compose arr size_array_except_by_distinct_is_zeroRhs)
            ascending]) post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_orderBy_equiv_of_funext (by
      intro r1 r2
      simp only [SortKey.lexCompare, SortKey.byExpr, List.foldl_cons,
        List.foldl_nil]
      rw [size_array_except_by_distinct_is_zero_comp_funcEq arr r1,
        size_array_except_by_distinct_is_zero_comp_funcEq arr r2])) post
    (runPipeline pre input)

theorem size_array_except_by_distinct_is_zero_groupBy
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    [DecidableEq (Row (size_array_except_by_distinct_is_zeroSchema name))]
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (GroupedDatabase (size_array_except_by_distinct_is_zeroSchema name)
        RowSchema) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (size_array_except_by_distinct_is_zeroRowLhs name arr)) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (size_array_except_by_distinct_is_zeroRowRhs name arr)) post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_groupBy_equiv_of_funext
      (size_array_except_by_distinct_is_zero_row_funcEq name arr)) post
    (runPipeline pre input)

theorem size_array_except_by_distinct_is_zero_dropDuplicates
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    [DecidableEq (Row (size_array_except_by_distinct_is_zeroSchema name))]
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (size_array_except_by_distinct_is_zeroRowLhs name arr)) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (size_array_except_by_distinct_is_zeroRowRhs name arr)) post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_dropDuplicates_equiv_of_funext
      (size_array_except_by_distinct_is_zero_row_funcEq name arr)) post
    (runPipeline pre input)
