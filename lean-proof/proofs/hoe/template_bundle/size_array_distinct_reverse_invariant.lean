import LeanDBProof.PropertySkeleton.Bundle.HOE
import LeanDBProof.Lemma.ListUtil

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

def size_array_distinct_reverse_invariantLhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.compose Expr.reverse Expr.arrayDistinct)
    Expr.size

def size_array_distinct_reverse_invariantRhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose Expr.arrayDistinct Expr.size

set_option linter.flexible false in
theorem size_array_distinct_reverse_invariant_funcEq :
    size_array_distinct_reverse_invariantLhs ≃
      size_array_distinct_reverse_invariantRhs := by
  intro xs
  simp [size_array_distinct_reverse_invariantLhs,
    size_array_distinct_reverse_invariantRhs, runExpr]
  exact (@Perm.eraseDups_length_eq (Option Int) instBEqOfDecidableEq
    instLawfulBEq (l1 := xs.reverse) (l2 := xs)) (List.reverse_perm xs)

def size_array_distinct_reverse_invariant :
    HoePair (List (Option Int)) Nat where
  lhs := size_array_distinct_reverse_invariantLhs
  rhs := size_array_distinct_reverse_invariantRhs
  funcEq := size_array_distinct_reverse_invariant_funcEq

theorem size_array_distinct_reverse_invariant_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (Schema.replaceAt
          (FindCol.proof (name := col_name)
            (ColType := List (Option Int))) Nat)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          ((Expr.byName col_name).compose
            size_array_distinct_reverse_invariantLhs))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          ((Expr.byName col_name).compose
            size_array_distinct_reverse_invariantRhs))
        Pipeline.nil +++ post)
      input := by
  exact size_array_distinct_reverse_invariant.rewriteWithColumnUpdate
    col_name pre post input

theorem size_array_distinct_reverse_invariant_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (RowSchema ⊕ [{ name := out_name, type := Nat }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          ((Expr.byName in_name).compose
            size_array_distinct_reverse_invariantLhs))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          ((Expr.byName in_name).compose
            size_array_distinct_reverse_invariantRhs))
        Pipeline.nil +++ post)
      input := by
  exact size_array_distinct_reverse_invariant.rewriteWithColumnAdd
    in_name out_name pre post input

theorem size_array_distinct_reverse_invariant_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Nat }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            ((Expr.byName in_name).compose
              size_array_distinct_reverse_invariantLhs)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            ((Expr.byName in_name).compose
              size_array_distinct_reverse_invariantRhs)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact size_array_distinct_reverse_invariant.rewriteSelect
    in_name out_name pre post input

theorem size_array_distinct_reverse_invariant_orderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [Ord Nat]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            ((Expr.byName in_name).compose
              size_array_distinct_reverse_invariantLhs)
            ascending])
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            ((Expr.byName in_name).compose
              size_array_distinct_reverse_invariantRhs)
            ascending])
        Pipeline.nil +++ post)
      input := by
  exact size_array_distinct_reverse_invariant.rewriteOrderBy
    in_name ascending pre post input

theorem size_array_distinct_reverse_invariant_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := out_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Nat }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            ((Expr.byName in_name).compose
              size_array_distinct_reverse_invariantLhs)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            ((Expr.byName in_name).compose
              size_array_distinct_reverse_invariantRhs)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact size_array_distinct_reverse_invariant.rewriteGroupBy
    in_name out_name pre post input

theorem size_array_distinct_reverse_invariant_dropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := key_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            ((Expr.byName in_name).compose
              size_array_distinct_reverse_invariantLhs)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            ((Expr.byName in_name).compose
              size_array_distinct_reverse_invariantRhs)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact size_array_distinct_reverse_invariant.rewriteDropDuplicates
    in_name key_name pre post input
