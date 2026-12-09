import LeanDBProof.PropertySkeleton.Raw.HOE

namespace LeanDBProof.Corollary.Raw.HOE
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # HOE instance: `size_reverse` (Raw / loose-arg form)

  Catalog entry: `size_reverse` (HOE,
  `proof_pipeline/candidate_generation/hoe/catalog`, from
  agentic-PBT/PS1 round_001).

  - `lhs_expr`: `F.size(F.reverse(F.col('arr')))`
  - `rhs_expr`: `F.size(F.col('arr'))`

  Reversing an array changes only element order, never cardinality, so
  both sides compute the array's length. A null array column makes both
  sides null the same way (the outer `Option` of `runExpr`).

  Shape: `Expr (List (Option Int)) Nat`. Applicable ops: 6
  (`withColumnUpdate` / `withColumnAdd` / `select` / `orderBy` /
  `groupBy` / `dropDuplicates`; `filter` needs `β = Bool`).

  This file is the Raw companion to
  `Corollary/Bundle/HOE/SizeReverse.lean`; each Pipeline-level
  corollary is one invocation of the matching
  `HOE_rewrite_<op>_of_funcEq` helper from
  `PropertySkeleton/Raw/HOE.lean`. -/

/-- Column-level LHS Expr: `size(reverse(arr))`. -/
def sizeReverseLhs : Expr (List (Option Int)) Nat :=
  Expr.compose Expr.reverse Expr.size

/-- Column-level RHS Expr: `size(arr)`. -/
def sizeReverseRhs : Expr (List (Option Int)) Nat :=
  Expr.size

/-- Column-level equivalence: `List.length_reverse`. -/
theorem sizeReverse_funcEq : sizeReverseLhs ≃ sizeReverseRhs := by
  intro l
  change some l.reverse.length = some l.length
  rw [List.length_reverse]

/-- In-place column update. -/
theorem hoe_size_reverse_updateCol
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [finder : FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (Schema.replaceAt finder.proof Nat)).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          (Expr.compose (Expr.byName col_name) sizeReverseLhs))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          (Expr.compose (Expr.byName col_name) sizeReverseRhs))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_withColumnUpdate_of_funcEq col_name sizeReverse_funcEq
    pre post input

/-- Append-new-column. -/
theorem hoe_size_reverse_appendCol
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (RowSchema ⊕ [⟨out_name, Nat⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (Expr.compose (Expr.byName in_name) sizeReverseLhs))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (Expr.compose (Expr.byName in_name) sizeReverseRhs))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_withColumnAdd_of_funcEq in_name out_name sizeReverse_funcEq
    pre post input

/-- Select `size(reverse(in_name))` as new column `out_name` (Nat);
    existing columns are dropped. -/
theorem hoe_size_reverse_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat [⟨out_name, Nat⟩]).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) sizeReverseLhs) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) sizeReverseRhs) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_select_of_funcEq in_name out_name sizeReverse_funcEq
    pre post input

/-- Sort rows by `size(reverse(in_name))`. -/
theorem hoe_size_reverse_sortBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose (Expr.byName in_name) sizeReverseLhs) ascending])
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose (Expr.byName in_name) sizeReverseRhs) ascending])
        Pipeline.nil +++ post) input :=
  HOE_rewrite_orderBy_of_funcEq in_name sizeReverse_funcEq ascending
    pre post input

/-- Group rows by `size(reverse(in_name))`. -/
theorem hoe_size_reverse_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [⟨out_name, Nat⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.grouped [⟨out_name, Nat⟩] RowSchema).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) sizeReverseLhs) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) sizeReverseRhs) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_groupBy_of_funcEq in_name out_name sizeReverse_funcEq
    pre post input

/-- Keep first representative per distinct `size(reverse(in_name))`. -/
theorem hoe_size_reverse_distinctOn
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [⟨key_name, Nat⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          (Expr.compose (Expr.byName in_name) sizeReverseLhs) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          (Expr.compose (Expr.byName in_name) sizeReverseRhs) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_dropDuplicates_of_funcEq in_name key_name sizeReverse_funcEq
    pre post input

end LeanDBProof.Corollary.Raw.HOE
