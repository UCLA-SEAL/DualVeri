import LeanDBProof.Basic
import LeanDBProof.Lemma

namespace LeanDBProof

def size_flatten_singleton_repeat_transformLhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.compose
      (Expr.arrayCompact
        (Expr.transform
          (Expr.id : Expr (List (Option Int)) (List (Option Int)))
          (Expr.arrayRepeat
            (Expr.id : Expr (Option Int) (Option Int))
            (Expr.lit (1 : Int)))))
      (Expr.flatten :
        Expr (List (List (Option (Option Int))))
          (List (Option (Option Int)))))
    (Expr.size : Expr (List (Option (Option Int))) Nat)

def size_flatten_singleton_repeat_transformRhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.id : Expr (List (Option Int)) (List (Option Int)))
    (Expr.size : Expr (List (Option Int)) Nat)

theorem size_flatten_singleton_repeat_transform_funcEq :
    size_flatten_singleton_repeat_transformLhs ≃
      size_flatten_singleton_repeat_transformRhs := by
  intro xs
  simp [size_flatten_singleton_repeat_transformLhs,
    size_flatten_singleton_repeat_transformRhs, runExpr]
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_comm]

def size_flatten_singleton_repeat_transformRowLhs
    {RowSchema : Schema} {arrName : ColName}
    [arrFinder : FindCol RowSchema arrName (List (Option Int))] :
    Expr (Row RowSchema) Nat :=
  Expr.compose (Expr.col arrFinder.proof)
    size_flatten_singleton_repeat_transformLhs

def size_flatten_singleton_repeat_transformRowRhs
    {RowSchema : Schema} {arrName : ColName}
    [arrFinder : FindCol RowSchema arrName (List (Option Int))] :
    Expr (Row RowSchema) Nat :=
  Expr.compose (Expr.col arrFinder.proof)
    size_flatten_singleton_repeat_transformRhs

theorem size_flatten_singleton_repeat_transform_rowFuncEq
    {RowSchema : Schema} {arrName : ColName}
    [arrFinder : FindCol RowSchema arrName (List (Option Int))] :
    size_flatten_singleton_repeat_transformRowLhs
      (RowSchema := RowSchema) (arrName := arrName) ≃
      size_flatten_singleton_repeat_transformRowRhs
        (RowSchema := RowSchema) (arrName := arrName) := by
  intro row
  simp [size_flatten_singleton_repeat_transformRowLhs,
    size_flatten_singleton_repeat_transformRowRhs, runExpr]
  cases Row.getCol arrFinder.proof row with
  | none => simp
  | some xs => exact size_flatten_singleton_repeat_transform_funcEq xs

theorem runPipeline_context_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    {op opAlt : DFOp InputKind OutputKind}
    (opEq : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (input : In) :
    runPipeline (((pre +++ Pipeline.consOp op Pipeline.nil) +++ post)) input =
      runPipeline (((pre +++ Pipeline.consOp opAlt Pipeline.nil) +++ post))
        input := by
  simp [runPipeline_append]
  exact congrArg (fun y => runPipeline post y) (opEq (runPipeline pre input))

theorem size_flatten_singleton_repeat_transform_withColumnUpdate
    {RowSchema : Schema} {In Out old : Type}
    {targetName arrName : ColName}
    [targetFinder : FindCol RowSchema targetName old]
    [arrFinder : FindCol RowSchema arrName (List (Option Int))]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt targetFinder.proof Nat)).toType Out)
    (input : In) :
    runPipeline
      (((pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate (finder := targetFinder) targetName
          (size_flatten_singleton_repeat_transformRowLhs
            (RowSchema := RowSchema) (arrName := arrName)))
        Pipeline.nil) +++ post)) input =
    runPipeline
      (((pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate (finder := targetFinder) targetName
          (size_flatten_singleton_repeat_transformRowRhs
            (RowSchema := RowSchema) (arrName := arrName)))
        Pipeline.nil) +++ post)) input := by
  apply runPipeline_context_of_DFOp_equiv
  apply DFOp_withColumnUpdate_equiv_of_funext
  exact size_flatten_singleton_repeat_transform_rowFuncEq
    (RowSchema := RowSchema) (arrName := arrName)

theorem size_flatten_singleton_repeat_transform_withColumnAdd
    {RowSchema : Schema} {In Out : Type} {newName arrName : ColName}
    [arrFinder : FindCol RowSchema arrName (List (Option Int))]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := newName, type := Nat }])).toType
        Out)
    (input : In) :
    runPipeline
      (((pre +++ Pipeline.consOp
        (DFOp.withColumnAdd newName
          (size_flatten_singleton_repeat_transformRowLhs
            (RowSchema := RowSchema) (arrName := arrName)))
        Pipeline.nil) +++ post)) input =
    runPipeline
      (((pre +++ Pipeline.consOp
        (DFOp.withColumnAdd newName
          (size_flatten_singleton_repeat_transformRowRhs
            (RowSchema := RowSchema) (arrName := arrName)))
        Pipeline.nil) +++ post)) input := by
  apply runPipeline_context_of_DFOp_equiv
  apply DFOp_withColumnAdd_equiv_of_funext
  exact size_flatten_singleton_repeat_transform_rowFuncEq
    (RowSchema := RowSchema) (arrName := arrName)

def size_flatten_singleton_repeat_transformSelectLhs
    {RowSchema : Schema} {arrName outName : ColName}
    [arrFinder : FindCol RowSchema arrName (List (Option Int))] :
    Expr (Row RowSchema) (Row [{ name := outName, type := Nat }]) :=
  Expr.consRow outName
    (size_flatten_singleton_repeat_transformRowLhs
      (RowSchema := RowSchema) (arrName := arrName))
    Expr.nilRow

def size_flatten_singleton_repeat_transformSelectRhs
    {RowSchema : Schema} {arrName outName : ColName}
    [arrFinder : FindCol RowSchema arrName (List (Option Int))] :
    Expr (Row RowSchema) (Row [{ name := outName, type := Nat }]) :=
  Expr.consRow outName
    (size_flatten_singleton_repeat_transformRowRhs
      (RowSchema := RowSchema) (arrName := arrName))
    Expr.nilRow

theorem size_flatten_singleton_repeat_transform_selectFuncEq
    {RowSchema : Schema} {arrName outName : ColName}
    [arrFinder : FindCol RowSchema arrName (List (Option Int))] :
    size_flatten_singleton_repeat_transformSelectLhs
      (RowSchema := RowSchema) (arrName := arrName) (outName := outName) ≃
      size_flatten_singleton_repeat_transformSelectRhs
        (RowSchema := RowSchema) (arrName := arrName) (outName := outName) := by
  intro row
  simp [size_flatten_singleton_repeat_transformSelectLhs,
    size_flatten_singleton_repeat_transformSelectRhs, runExpr]
  exact congrArg (fun v => (v, ()))
    (size_flatten_singleton_repeat_transform_rowFuncEq
      (RowSchema := RowSchema) (arrName := arrName) row)

theorem size_flatten_singleton_repeat_transform_select
    {RowSchema : Schema} {In Out : Type} {arrName outName : ColName}
    [arrFinder : FindCol RowSchema arrName (List (Option Int))]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := outName, type := Nat }]).toType Out)
    (input : In) :
    runPipeline
      (((pre +++ Pipeline.consOp
        (DFOp.select
          (size_flatten_singleton_repeat_transformSelectLhs
            (RowSchema := RowSchema) (arrName := arrName)
            (outName := outName)))
        Pipeline.nil) +++ post)) input =
    runPipeline
      (((pre +++ Pipeline.consOp
        (DFOp.select
          (size_flatten_singleton_repeat_transformSelectRhs
            (RowSchema := RowSchema) (arrName := arrName)
            (outName := outName)))
        Pipeline.nil) +++ post)) input := by
  apply runPipeline_context_of_DFOp_equiv
  apply DFOp_select_equiv_of_funext
  exact size_flatten_singleton_repeat_transform_selectFuncEq
    (RowSchema := RowSchema) (arrName := arrName) (outName := outName)

theorem size_flatten_singleton_repeat_transform_orderBy
    {RowSchema : Schema} {In Out : Type} {arrName : ColName}
    [arrFinder : FindCol RowSchema arrName (List (Option Int))]
    (ascending : Bool)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
      (((pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (size_flatten_singleton_repeat_transformRowLhs
              (RowSchema := RowSchema) (arrName := arrName)) ascending])
        Pipeline.nil) +++ post)) input =
    runPipeline
      (((pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (size_flatten_singleton_repeat_transformRowRhs
              (RowSchema := RowSchema) (arrName := arrName)) ascending])
        Pipeline.nil) +++ post)) input := by
  apply runPipeline_context_of_DFOp_equiv
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  have h1 := size_flatten_singleton_repeat_transform_rowFuncEq
    (RowSchema := RowSchema) (arrName := arrName) r1
  have h2 := size_flatten_singleton_repeat_transform_rowFuncEq
    (RowSchema := RowSchema) (arrName := arrName) r2
  simp [SortKey.lexCompare, SortKey.byExpr, h1, h2]

theorem size_flatten_singleton_repeat_transform_groupBy
    {RowSchema : Schema} {In Out : Type} {arrName keyName : ColName}
    [arrFinder : FindCol RowSchema arrName (List (Option Int))]
    [DecidableEq (Row [{ name := keyName, type := Nat }])]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := keyName, type := Nat }] RowSchema).toType
        Out)
    (input : In) :
    runPipeline
      (((pre +++ Pipeline.consOp
        (DFOp.groupBy
          (size_flatten_singleton_repeat_transformSelectLhs
            (RowSchema := RowSchema) (arrName := arrName)
            (outName := keyName)))
        Pipeline.nil) +++ post)) input =
    runPipeline
      (((pre +++ Pipeline.consOp
        (DFOp.groupBy
          (size_flatten_singleton_repeat_transformSelectRhs
            (RowSchema := RowSchema) (arrName := arrName)
            (outName := keyName)))
        Pipeline.nil) +++ post)) input := by
  apply runPipeline_context_of_DFOp_equiv
  apply DFOp_groupBy_equiv_of_funext
  exact size_flatten_singleton_repeat_transform_selectFuncEq
    (RowSchema := RowSchema) (arrName := arrName) (outName := keyName)

theorem size_flatten_singleton_repeat_transform_dropDuplicates
    {RowSchema : Schema} {In Out : Type} {arrName keyName : ColName}
    [arrFinder : FindCol RowSchema arrName (List (Option Int))]
    [DecidableEq (Row [{ name := keyName, type := Nat }])]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
      (((pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (size_flatten_singleton_repeat_transformSelectLhs
            (RowSchema := RowSchema) (arrName := arrName)
            (outName := keyName)))
        Pipeline.nil) +++ post)) input =
    runPipeline
      (((pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (size_flatten_singleton_repeat_transformSelectRhs
            (RowSchema := RowSchema) (arrName := arrName)
            (outName := keyName)))
        Pipeline.nil) +++ post)) input := by
  apply runPipeline_context_of_DFOp_equiv
  apply DFOp_dropDuplicates_equiv_of_funext
  exact size_flatten_singleton_repeat_transform_selectFuncEq
    (RowSchema := RowSchema) (arrName := arrName) (outName := keyName)

end LeanDBProof
