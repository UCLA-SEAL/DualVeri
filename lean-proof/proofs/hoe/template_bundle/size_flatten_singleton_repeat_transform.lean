import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

abbrev SizeFlattenInput := List (Option Int)

def size_flatten_singleton_repeat_transformLhs :
    Expr SizeFlattenInput Nat :=
  ((Expr.arrayCompact
        (Expr.transform (Expr.id : Expr SizeFlattenInput SizeFlattenInput)
          (Expr.arrayRepeat (Expr.id : Expr (Option Int) (Option Int))
            (Expr.lit (1 : Int))))).compose Expr.flatten).compose Expr.size

def size_flatten_singleton_repeat_transformRhs :
    Expr SizeFlattenInput Nat :=
  (Expr.id : Expr SizeFlattenInput SizeFlattenInput).compose Expr.size

private theorem size_flatten_singleton_repeat_transform_length
    (xs : SizeFlattenInput) :
    (List.map (List.length ∘ fun x : Option Int => [some x]) xs).sum =
      xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.add_comm]

theorem size_flatten_singleton_repeat_transform_funcEq :
    size_flatten_singleton_repeat_transformLhs ≃
      size_flatten_singleton_repeat_transformRhs := by
  intro input
  simpa [size_flatten_singleton_repeat_transformLhs,
    size_flatten_singleton_repeat_transformRhs, runExpr]
    using size_flatten_singleton_repeat_transform_length input

def size_flatten_singleton_repeat_transform :
    HoePair SizeFlattenInput Nat where
  lhs := size_flatten_singleton_repeat_transformLhs
  rhs := size_flatten_singleton_repeat_transformRhs
  funcEq := size_flatten_singleton_repeat_transform_funcEq

theorem size_flatten_singleton_repeat_transform_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type} (col_name : ColName)
    [FindCol RowSchema col_name SizeFlattenInput]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Nat)).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          ((Expr.byName col_name).compose
            size_flatten_singleton_repeat_transformLhs)) Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          ((Expr.byName col_name).compose
            size_flatten_singleton_repeat_transformRhs)) Pipeline.nil +++ post)
      input := by
  exact size_flatten_singleton_repeat_transform.rewriteWithColumnUpdate
    col_name pre post input

theorem size_flatten_singleton_repeat_transform_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name SizeFlattenInput]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Nat }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          ((Expr.byName in_name).compose
            size_flatten_singleton_repeat_transformLhs)) Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          ((Expr.byName in_name).compose
            size_flatten_singleton_repeat_transformRhs)) Pipeline.nil +++ post)
      input := by
  exact size_flatten_singleton_repeat_transform.rewriteWithColumnAdd
    in_name out_name pre post input

theorem size_flatten_singleton_repeat_transform_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name SizeFlattenInput]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [{ name := out_name, type := Nat }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          ((Expr.byName in_name).compose
            size_flatten_singleton_repeat_transformLhs) Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          ((Expr.byName in_name).compose
            size_flatten_singleton_repeat_transformRhs) Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact size_flatten_singleton_repeat_transform.rewriteSelect
    in_name out_name pre post input

theorem size_flatten_singleton_repeat_transform_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type} (in_name : ColName)
    [FindCol RowSchema in_name SizeFlattenInput] (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          ((Expr.byName in_name).compose
            size_flatten_singleton_repeat_transformLhs) ascending])
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          ((Expr.byName in_name).compose
            size_flatten_singleton_repeat_transformRhs) ascending])
        Pipeline.nil +++ post)
      input := by
  exact size_flatten_singleton_repeat_transform.rewriteOrderBy
    in_name ascending pre post input

theorem size_flatten_singleton_repeat_transform_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name SizeFlattenInput]
    [DecidableEq (Row [{ name := out_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Nat }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          ((Expr.byName in_name).compose
            size_flatten_singleton_repeat_transformLhs) Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          ((Expr.byName in_name).compose
            size_flatten_singleton_repeat_transformRhs) Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact size_flatten_singleton_repeat_transform.rewriteGroupBy
    in_name out_name pre post input

theorem size_flatten_singleton_repeat_transform_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name SizeFlattenInput]
    [DecidableEq (Row [{ name := key_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          ((Expr.byName in_name).compose
            size_flatten_singleton_repeat_transformLhs) Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          ((Expr.byName in_name).compose
            size_flatten_singleton_repeat_transformRhs) Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact size_flatten_singleton_repeat_transform.rewriteDropDuplicates
    in_name key_name pre post input

end LeanDBProof
