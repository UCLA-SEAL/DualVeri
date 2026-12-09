import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

def size_sign_partition_vs_non_null_filterLhs :
    Expr (List (Option Int)) Nat :=
  Expr.add
    ((Expr.filter Expr.id
        (Expr.and Expr.isNotNull
          (Expr.lt Expr.id (Expr.lit (some (0 : Int)))))).compose Expr.size)
    ((Expr.filter Expr.id
        (Expr.and Expr.isNotNull
          (Expr.ge Expr.id (Expr.lit (some (0 : Int)))))).compose Expr.size)

def size_sign_partition_vs_non_null_filterRhs :
    Expr (List (Option Int)) Nat :=
  (Expr.filter Expr.id Expr.isNotNull).compose Expr.size

theorem size_sign_partition_vs_non_null_filter_funcEq :
    Expr.equiv size_sign_partition_vs_non_null_filterLhs
      size_sign_partition_vs_non_null_filterRhs := by
  intro input
  simp [size_sign_partition_vs_non_null_filterLhs,
    size_sign_partition_vs_non_null_filterRhs, runExpr]
  induction input with
  | nil => simp
  | cons a xs ih =>
      cases a with
      | none => simp [ih]
      | some i =>
          cases h : compare (some i) (some (0 : Int)) <;>
            simp [h]
          all_goals omega

def size_sign_partition_vs_non_null_filter :
    HoePair (List (Option Int)) Nat where
  lhs := size_sign_partition_vs_non_null_filterLhs
  rhs := size_sign_partition_vs_non_null_filterRhs
  funcEq := size_sign_partition_vs_non_null_filter_funcEq

theorem size_sign_partition_vs_non_null_filter_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type} (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt
        (FindCol.proof (RowSchema := RowSchema) (name := col_name)
          (ColType := List (Option Int))) Nat)).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              size_sign_partition_vs_non_null_filterLhs))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              size_sign_partition_vs_non_null_filterRhs))
          Pipeline.nil +++ post) input := by
  exact size_sign_partition_vs_non_null_filter.rewriteWithColumnUpdate
    col_name pre post input

theorem size_sign_partition_vs_non_null_filter_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Nat }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              size_sign_partition_vs_non_null_filterLhs))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              size_sign_partition_vs_non_null_filterRhs))
          Pipeline.nil +++ post) input := by
  exact size_sign_partition_vs_non_null_filter.rewriteWithColumnAdd
    in_name out_name pre post input

theorem size_sign_partition_vs_non_null_filter_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [{ name := out_name, type := Nat }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select (Expr.consRow out_name
            ((Expr.byName in_name).compose
              size_sign_partition_vs_non_null_filterLhs)
            Expr.nilRow)) Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select (Expr.consRow out_name
            ((Expr.byName in_name).compose
              size_sign_partition_vs_non_null_filterRhs)
            Expr.nilRow)) Pipeline.nil +++ post) input := by
  exact size_sign_partition_vs_non_null_filter.rewriteSelect
    in_name out_name pre post input

theorem size_sign_partition_vs_non_null_filter_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type} (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))] (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy [SortKey.byExpr
            ((Expr.byName in_name).compose
              size_sign_partition_vs_non_null_filterLhs) ascending])
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy [SortKey.byExpr
            ((Expr.byName in_name).compose
              size_sign_partition_vs_non_null_filterRhs) ascending])
          Pipeline.nil +++ post) input := by
  exact size_sign_partition_vs_non_null_filter.rewriteOrderBy
    in_name ascending pre post input

theorem size_sign_partition_vs_non_null_filter_rewriteGroupBy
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
          (DFOp.groupBy (Expr.consRow out_name
            ((Expr.byName in_name).compose
              size_sign_partition_vs_non_null_filterLhs)
            Expr.nilRow)) Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy (Expr.consRow out_name
            ((Expr.byName in_name).compose
              size_sign_partition_vs_non_null_filterRhs)
            Expr.nilRow)) Pipeline.nil +++ post) input := by
  exact size_sign_partition_vs_non_null_filter.rewriteGroupBy
    in_name out_name pre post input

theorem size_sign_partition_vs_non_null_filter_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := key_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates (Expr.consRow key_name
            ((Expr.byName in_name).compose
              size_sign_partition_vs_non_null_filterLhs)
            Expr.nilRow)) Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates (Expr.consRow key_name
            ((Expr.byName in_name).compose
              size_sign_partition_vs_non_null_filterRhs)
            Expr.nilRow)) Pipeline.nil +++ post) input := by
  exact size_sign_partition_vs_non_null_filter.rewriteDropDuplicates
    in_name key_name pre post input
