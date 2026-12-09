import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

def string_array_insert_middle_join_null_replacementBuiltin : Expr String String :=
  Expr.arrayJoin
    (Expr.arrayInsert
      (Expr.consArr Expr.id (Expr.consArr Expr.id Expr.nilArr))
      (2 : Int)
      Expr.id)
    "|"
    (some "<NULL>")

def string_array_insert_middle_join_null_replacementUdf : Expr String String :=
  Expr.udf "string_array_insert_middle_join_null_replacement"
    (fun x => some (x ++ "|" ++ x ++ "|" ++ x))

theorem string_array_insert_middle_join_null_replacement_funcEq
    (x : String) :
    runExpr string_array_insert_middle_join_null_replacementBuiltin x =
      runExpr string_array_insert_middle_join_null_replacementUdf x := by
  simp [string_array_insert_middle_join_null_replacementBuiltin,
    string_array_insert_middle_join_null_replacementUdf, runExpr,
    arrayInsertImpl, String.append_assoc]

theorem string_array_insert_middle_join_null_replacement_composeEq
    {α : Type} (arg : Expr α String) (x : α) :
    runExpr
        (Expr.compose arg
          string_array_insert_middle_join_null_replacementBuiltin) x =
      runExpr
        (Expr.compose arg
          string_array_insert_middle_join_null_replacementUdf) x := by
  simp only [runExpr]
  cases runExpr arg x with
  | none => rfl
  | some y =>
      exact string_array_insert_middle_join_null_replacement_funcEq y

theorem swapInPipeline_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    {op opAlt : DFOp InputKind OutputKind}
    (opEq : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt post) input := by
  rw [runPipeline_append, runPipeline_append]
  simp only [runPipeline]
  exact congrArg (fun data => runPipeline post data)
    (opEq (runPipeline pre input))

theorem string_array_insert_middle_join_null_replacement_withColumnUpdate
    {RowSchema : Schema} {name : ColName} {γ : Type}
    [FindCol RowSchema name γ]
    {In Out : Type}
    (arg : Expr (Row RowSchema) String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt (FindCol.proof) String)).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (Expr.compose arg
              string_array_insert_middle_join_null_replacementBuiltin))
          post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (Expr.compose arg
              string_array_insert_middle_join_null_replacementUdf))
          post) input := by
  apply swapInPipeline_of_DFOp_equiv
  apply DFOp_withColumnUpdate_equiv_of_funext
  intro row
  exact string_array_insert_middle_join_null_replacement_composeEq arg row

theorem string_array_insert_middle_join_null_replacement_withColumnAdd
    {RowSchema : Schema} (name : ColName)
    {In Out : Type}
    (arg : Expr (Row RowSchema) String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := name, type := String }])).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (Expr.compose arg
              string_array_insert_middle_join_null_replacementBuiltin))
          post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (Expr.compose arg
              string_array_insert_middle_join_null_replacementUdf))
          post) input := by
  apply swapInPipeline_of_DFOp_equiv
  apply DFOp_withColumnAdd_equiv_of_funext
  intro row
  exact string_array_insert_middle_join_null_replacement_composeEq arg row

def string_array_insert_middle_join_null_replacementRowExpr
    {α : Type} (arg : Expr α String) :
    Expr α (Row [{ name := "value", type := String }]) :=
  Expr.consRow "value"
    (Expr.compose arg string_array_insert_middle_join_null_replacementBuiltin)
    Expr.nilRow

def string_array_insert_middle_join_null_replacementRowExprUdf
    {α : Type} (arg : Expr α String) :
    Expr α (Row [{ name := "value", type := String }]) :=
  Expr.consRow "value"
    (Expr.compose arg string_array_insert_middle_join_null_replacementUdf)
    Expr.nilRow

theorem string_array_insert_middle_join_null_replacement_rowExprEq
    {α : Type} (arg : Expr α String) (x : α) :
    runExpr
        (string_array_insert_middle_join_null_replacementRowExpr arg) x =
      runExpr
        (string_array_insert_middle_join_null_replacementRowExprUdf arg) x := by
  simp only [string_array_insert_middle_join_null_replacementRowExpr,
    string_array_insert_middle_join_null_replacementRowExprUdf, runExpr]
  exact congrArg (fun o => Option.map (fun r => (o, r)) (some ()))
    (string_array_insert_middle_join_null_replacement_composeEq arg x)

theorem string_array_insert_middle_join_null_replacement_select
    {RowSchema : Schema} {In Out : Type}
    (arg : Expr (Row RowSchema) String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := "value", type := String }]).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (string_array_insert_middle_join_null_replacementRowExpr arg))
          post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (string_array_insert_middle_join_null_replacementRowExprUdf arg))
          post) input := by
  apply swapInPipeline_of_DFOp_equiv
  apply DFOp_select_equiv_of_funext
  intro row
  exact string_array_insert_middle_join_null_replacement_rowExprEq arg row

theorem string_array_insert_middle_join_null_replacement_orderBy
    {RowSchema : Schema} {In Out : Type}
    (arg : Expr (Row RowSchema) String)
    (ascending : Bool)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (Expr.compose arg
                string_array_insert_middle_join_null_replacementBuiltin)
              ascending])
          post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (Expr.compose arg
                string_array_insert_middle_join_null_replacementUdf)
              ascending])
          post) input := by
  apply swapInPipeline_of_DFOp_equiv
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr,
    string_array_insert_middle_join_null_replacement_composeEq]

theorem string_array_insert_middle_join_null_replacement_groupBy
    {RowSchema : Schema} {In Out : Type}
    (arg : Expr (Row RowSchema) String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := "value", type := String }] RowSchema).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (string_array_insert_middle_join_null_replacementRowExpr arg))
          post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (string_array_insert_middle_join_null_replacementRowExprUdf arg))
          post) input := by
  apply swapInPipeline_of_DFOp_equiv
  apply DFOp_groupBy_equiv_of_funext
  intro row
  exact string_array_insert_middle_join_null_replacement_rowExprEq arg row

theorem string_array_insert_middle_join_null_replacement_dropDuplicates
    {RowSchema : Schema} {In Out : Type}
    (arg : Expr (Row RowSchema) String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (string_array_insert_middle_join_null_replacementRowExpr arg))
          post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (string_array_insert_middle_join_null_replacementRowExprUdf arg))
          post) input := by
  apply swapInPipeline_of_DFOp_equiv
  apply DFOp_dropDuplicates_equiv_of_funext
  intro row
  exact string_array_insert_middle_join_null_replacement_rowExprEq arg row

end LeanDBProof
