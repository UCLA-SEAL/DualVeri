import LeanDBProof.PropertySkeleton.Raw.HOE

namespace LeanDBProof.PropertySkeleton.Bundle
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # HOE: Pipeline fragment replacement (bundled form)

  Two bundled presentations, one per abstraction level:

  - `HoeInstance MidIn MidOut` records two pipeline *fragments* with a
    proof they compute the same function — the fully general form
    (fragments may span several ops). Pipeline-level rewrites are
    obtained by `<bundle>.replace pre post input`, reusing the
    loose-argument `HOE_rewrite_fragment` from `Raw.HOE`.

  - `HoePair α β` records a *column-level* LHS / RHS Expr pair together
    with the pointwise equivalence (`funcEq`) between them — the shape
    of an HOE catalog entry. Because the equivalence lives as a field,
    every inhabitant is a valid substitution pair by construction. Each
    per-DFOp dispatch helper from `Raw.HOE` is mirrored as a method on
    `HoePair`, so a catalog entry's pipeline-level facts are obtained by
    dot-notation calls — e.g. `fooPair.rewriteSelect …` — uniformly
    across all op shapes (exactly as `UdfPair` mirrors `Raw.UDF`). -/

structure HoeInstance (MidIn MidOut : Type) where
  mid : Pipeline MidIn MidOut
  midAlt : Pipeline MidIn MidOut
  equiv : mid ≋ midAlt

/-- Pipeline-level fragment-replacement equation for an `HoeInstance`. -/
theorem HoeInstance.replace
    {PreInput MidIn MidOut PostOutput : Type}
    (h : HoeInstance MidIn MidOut)
    (pre : Pipeline PreInput MidIn) (post : Pipeline MidOut PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ h.mid +++ post) input
      = runPipeline (pre +++ h.midAlt +++ post) input :=
  HOE_rewrite_fragment pre post input h.equiv

/-! ## Column-level bundled form (`HoePair`) -/

structure HoePair (α β : Type) where
  lhs : Expr α β
  rhs : Expr α β
  funcEq : lhs ≃ rhs

namespace HoePair

/-- Lift `HoePair` into `DFOp.withColumnUpdate`. -/
theorem rewriteWithColumnUpdate
    {α β : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : HoePair α β)
    (col_name : ColName) [FindCol RowSchema col_name α]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat
                (Schema.replaceAt (FindCol.proof
                  (RowSchema := RowSchema) (name := col_name)
                  (ColType := α)) β)).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          (Expr.compose (Expr.byName col_name) p.lhs))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          (Expr.compose (Expr.byName col_name) p.rhs))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_withColumnUpdate_of_funcEq col_name p.funcEq pre post input

/-- Lift `HoePair _ Bool` into `DFOp.filter`. -/
theorem rewriteFilter
    {α : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : HoePair α Bool)
    (in_name : ColName) [FindCol RowSchema in_name α]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose (Expr.byName in_name) p.lhs))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose (Expr.byName in_name) p.rhs))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_filter_of_funcEq in_name p.funcEq pre post input

/-- Lift `HoePair` into `DFOp.withColumnAdd`. -/
theorem rewriteWithColumnAdd
    {α β : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : HoePair α β)
    (in_name out_name : ColName) [FindCol RowSchema in_name α]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (RowSchema ⊕ [⟨out_name, β⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (Expr.compose (Expr.byName in_name) p.lhs))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (Expr.compose (Expr.byName in_name) p.rhs))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_withColumnAdd_of_funcEq in_name out_name p.funcEq
    pre post input

/-- Lift `HoePair` into single-column-output `DFOp.select`. -/
theorem rewriteSelect
    {α β : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : HoePair α β)
    (in_name out_name : ColName) [FindCol RowSchema in_name α]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat [⟨out_name, β⟩]).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) p.lhs) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) p.rhs) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_select_of_funcEq in_name out_name p.funcEq pre post input

/-- Lift `HoePair` (with `[Ord β]`) into single-key `DFOp.orderBy`. -/
theorem rewriteOrderBy
    {α β : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : HoePair α β)
    (in_name : ColName) [FindCol RowSchema in_name α] [Ord β]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose (Expr.byName in_name) p.lhs) ascending])
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose (Expr.byName in_name) p.rhs) ascending])
        Pipeline.nil +++ post) input :=
  HOE_rewrite_orderBy_of_funcEq in_name p.funcEq ascending pre post input

/-- Lift `HoePair` (with decidable key Row) into single-key
    `DFOp.groupBy`. -/
theorem rewriteGroupBy
    {α β : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : HoePair α β)
    (in_name out_name : ColName) [FindCol RowSchema in_name α]
    [DecidableEq (Row [⟨out_name, β⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.grouped [⟨out_name, β⟩] RowSchema).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) p.lhs) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) p.rhs) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_groupBy_of_funcEq in_name out_name p.funcEq pre post input

/-- Lift `HoePair` (with decidable key Row) into single-key
    `DFOp.dropDuplicates`. -/
theorem rewriteDropDuplicates
    {α β : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : HoePair α β)
    (in_name key_name : ColName) [FindCol RowSchema in_name α]
    [DecidableEq (Row [⟨key_name, β⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          (Expr.compose (Expr.byName in_name) p.lhs) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          (Expr.compose (Expr.byName in_name) p.rhs) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_dropDuplicates_of_funcEq in_name key_name p.funcEq
    pre post input

end HoePair

end LeanDBProof.PropertySkeleton.Bundle
