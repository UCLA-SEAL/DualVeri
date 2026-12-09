import LeanDBProof.PropertySkeleton.Raw.UDF

namespace LeanDBProof.PropertySkeleton.Bundle
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # UDF: UDF Counterpart Equivalence Rewrite (bundled form)

  `UdfPair α β` records a builtin / UDF column-level Expr pair
  together with the pointwise equivalence (`funcEq`) between them.
  Because the equivalence lives as a field, every inhabitant is a
  valid substitution pair by construction.

  Each per-DFOp dispatch helper from `Raw.UDF` is mirrored as a
  method on `UdfPair`, so a catalog entry's pipeline-level facts are
  obtained by dot-notation calls — e.g. `fooPair.rewriteSelect …` —
  uniformly across all op shapes. -/

structure UdfPair (α β : Type) where
  builtin : Expr α β
  udf     : Expr α β
  funcEq  : udf ≃ builtin

namespace UdfPair

/-- Lift `UdfPair` into `DFOp.withColumnUpdate`. -/
theorem rewriteWithColumnUpdate
    {α β : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair α β)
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
          (Expr.compose (Expr.byName col_name) p.builtin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          (Expr.compose (Expr.byName col_name) p.udf))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_withColumnUpdate_of_funcEq col_name p.funcEq pre post input

/-- Lift `UdfPair _ Bool` into `DFOp.filter`. -/
theorem rewriteFilter
    {α : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair α Bool)
    (in_name : ColName) [FindCol RowSchema in_name α]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose (Expr.byName in_name) p.builtin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose (Expr.byName in_name) p.udf))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_filter_of_funcEq in_name p.funcEq pre post input

/-- Lift `UdfPair` into `DFOp.withColumnAdd`. -/
theorem rewriteWithColumnAdd
    {α β : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair α β)
    (in_name out_name : ColName) [FindCol RowSchema in_name α]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (RowSchema ⊕ [⟨out_name, β⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (Expr.compose (Expr.byName in_name) p.builtin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (Expr.compose (Expr.byName in_name) p.udf))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_withColumnAdd_of_funcEq in_name out_name p.funcEq
    pre post input

/-- Lift `UdfPair` into single-column-output `DFOp.select`. -/
theorem rewriteSelect
    {α β : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair α β)
    (in_name out_name : ColName) [FindCol RowSchema in_name α]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat [⟨out_name, β⟩]).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) p.builtin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) p.udf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_select_of_funcEq in_name out_name p.funcEq pre post input

/-- Lift `UdfPair` (with `[Ord β]`) into single-key `DFOp.orderBy`. -/
theorem rewriteOrderBy
    {α β : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair α β)
    (in_name : ColName) [FindCol RowSchema in_name α] [Ord β]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose (Expr.byName in_name) p.builtin) ascending])
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose (Expr.byName in_name) p.udf) ascending])
        Pipeline.nil +++ post) input :=
  UDF_rewrite_orderBy_of_funcEq in_name p.funcEq ascending pre post input

/-- Lift `UdfPair` (with decidable key Row) into single-key
    `DFOp.groupBy`. -/
theorem rewriteGroupBy
    {α β : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair α β)
    (in_name out_name : ColName) [FindCol RowSchema in_name α]
    [DecidableEq (Row [⟨out_name, β⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.grouped [⟨out_name, β⟩] RowSchema).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) p.builtin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) p.udf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_groupBy_of_funcEq in_name out_name p.funcEq pre post input

/-- Lift `UdfPair` (with decidable key Row) into single-key
    `DFOp.dropDuplicates`. -/
theorem rewriteDropDuplicates
    {α β : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair α β)
    (in_name key_name : ColName) [FindCol RowSchema in_name α]
    [DecidableEq (Row [⟨key_name, β⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          (Expr.compose (Expr.byName in_name) p.builtin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          (Expr.compose (Expr.byName in_name) p.udf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_dropDuplicates_of_funcEq in_name key_name p.funcEq
    pre post input

end UdfPair

/-! ## Binary (two-column) bundled form

  `UdfPair2 α β γ` records a builtin / UDF pair of two-input column
  Exprs over the product input `α × β`, together with the pointwise
  equivalence (`funcEq`) between them. Each `Raw.UDF` binary dispatch
  helper is mirrored as a dot-notation method, exactly as `UdfPair`
  mirrors the single-input helpers. -/

structure UdfPair2 (α β γ : Type) where
  builtin : Expr (α × β) γ
  udf     : Expr (α × β) γ
  funcEq  : udf ≃ builtin

namespace UdfPair2

/-- Lift `UdfPair2` into `DFOp.withColumnUpdate` on `target_name`. -/
theorem rewriteWithColumnUpdate
    {α β γ τ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair2 α β γ)
    (target_name in_name1 in_name2 : ColName)
    [finder : FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (Schema.replaceAt finder.proof γ)).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          p.builtin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          p.udf))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_withColumnUpdate2_of_funcEq target_name in_name1 in_name2
    p.funcEq pre post input

/-- Lift `UdfPair2 _ _ Bool` into `DFOp.filter`. -/
theorem rewriteFilter
    {α β : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair2 α β Bool)
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          p.builtin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          p.udf))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_filter2_of_funcEq in_name1 in_name2 p.funcEq pre post input

/-- Lift `UdfPair2` into `DFOp.withColumnAdd`. -/
theorem rewriteWithColumnAdd
    {α β γ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair2 α β γ)
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (RowSchema ⊕ [⟨out_name, γ⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          p.builtin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          p.udf))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_withColumnAdd2_of_funcEq in_name1 in_name2 out_name
    p.funcEq pre post input

/-- Lift `UdfPair2` into single-column-output `DFOp.select`. -/
theorem rewriteSelect
    {α β γ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair2 α β γ)
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat [⟨out_name, γ⟩]).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          p.builtin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          p.udf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_select2_of_funcEq in_name1 in_name2 out_name
    p.funcEq pre post input

/-- Lift `UdfPair2` (with `[Ord γ]`) into single-key `DFOp.orderBy`. -/
theorem rewriteOrderBy
    {α β γ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair2 α β γ)
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β] [Ord γ]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          p.builtin) ascending])
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          p.udf) ascending])
        Pipeline.nil +++ post) input :=
  UDF_rewrite_orderBy2_of_funcEq in_name1 in_name2 p.funcEq ascending
    pre post input

/-- Lift `UdfPair2` (with decidable key Row) into single-key
    `DFOp.groupBy`. -/
theorem rewriteGroupBy
    {α β γ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair2 α β γ)
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [DecidableEq (Row [⟨out_name, γ⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.grouped [⟨out_name, γ⟩] RowSchema).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          p.builtin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          p.udf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_groupBy2_of_funcEq in_name1 in_name2 out_name
    p.funcEq pre post input

/-- Lift `UdfPair2` (with decidable key Row) into single-key
    `DFOp.dropDuplicates`. -/
theorem rewriteDropDuplicates
    {α β γ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair2 α β γ)
    (in_name1 in_name2 key_name : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [DecidableEq (Row [⟨key_name, γ⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          p.builtin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          p.udf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_dropDuplicates2_of_funcEq in_name1 in_name2 key_name
    p.funcEq pre post input

end UdfPair2

/-! ## Ternary (three-column) bundled form

  `UdfPair3 α β γ δ` records a builtin / UDF pair of three-input
  column Exprs over the product input `α × β × γ`, with the pointwise
  equivalence (`funcEq`). Mirrors `UdfPair2`. Strict carrier — see the
  scope note in `Raw.UDF`'s ternary section. -/

structure UdfPair3 (α β γ δ : Type) where
  builtin : Expr (α × β × γ) δ
  udf     : Expr (α × β × γ) δ
  funcEq  : udf ≃ builtin

namespace UdfPair3

/-- Lift `UdfPair3` into `DFOp.withColumnUpdate` on `target_name`. -/
theorem rewriteWithColumnUpdate
    {α β γ δ τ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair3 α β γ δ)
    (target_name in_name1 in_name2 in_name3 : ColName)
    [finder : FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [FindCol RowSchema in_name3 γ]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (Schema.replaceAt finder.proof δ)).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          p.builtin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          p.udf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_withColumnUpdate3_of_funcEq target_name in_name1 in_name2
    in_name3 p.funcEq pre post input

/-- Lift `UdfPair3 _ _ _ Bool` into `DFOp.filter`. -/
theorem rewriteFilter
    {α β γ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair3 α β γ Bool)
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [FindCol RowSchema in_name3 γ]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          p.builtin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          p.udf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_filter3_of_funcEq in_name1 in_name2 in_name3 p.funcEq
    pre post input

/-- Lift `UdfPair3` into `DFOp.withColumnAdd`. -/
theorem rewriteWithColumnAdd
    {α β γ δ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair3 α β γ δ)
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [FindCol RowSchema in_name3 γ]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (RowSchema ⊕ [⟨out_name, δ⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          p.builtin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          p.udf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_withColumnAdd3_of_funcEq in_name1 in_name2 in_name3 out_name
    p.funcEq pre post input

/-- Lift `UdfPair3` into single-column-output `DFOp.select`. -/
theorem rewriteSelect
    {α β γ δ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair3 α β γ δ)
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [FindCol RowSchema in_name3 γ]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat [⟨out_name, δ⟩]).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          p.builtin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          p.udf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_select3_of_funcEq in_name1 in_name2 in_name3 out_name
    p.funcEq pre post input

/-- Lift `UdfPair3` (with `[Ord δ]`) into single-key `DFOp.orderBy`. -/
theorem rewriteOrderBy
    {α β γ δ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair3 α β γ δ)
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [FindCol RowSchema in_name3 γ] [Ord δ]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          p.builtin) ascending]) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          p.udf) ascending]) Pipeline.nil +++ post) input :=
  UDF_rewrite_orderBy3_of_funcEq in_name1 in_name2 in_name3 p.funcEq
    ascending pre post input

/-- Lift `UdfPair3` (with decidable key Row) into single-key
    `DFOp.groupBy`. -/
theorem rewriteGroupBy
    {α β γ δ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair3 α β γ δ)
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [FindCol RowSchema in_name3 γ]
    [DecidableEq (Row [⟨out_name, δ⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.grouped [⟨out_name, δ⟩] RowSchema).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          p.builtin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          p.udf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_groupBy3_of_funcEq in_name1 in_name2 in_name3 out_name
    p.funcEq pre post input

/-- Lift `UdfPair3` (with decidable key Row) into single-key
    `DFOp.dropDuplicates`. -/
theorem rewriteDropDuplicates
    {α β γ δ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair3 α β γ δ)
    (in_name1 in_name2 in_name3 key_name : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [FindCol RowSchema in_name3 γ]
    [DecidableEq (Row [⟨key_name, δ⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          p.builtin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          p.udf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_dropDuplicates3_of_funcEq in_name1 in_name2 in_name3 key_name
    p.funcEq pre post input

end UdfPair3

/-! ## Quaternary (four-column) bundled form

  `UdfPair4 α β γ δ ε` records a builtin / UDF pair of four-input
  column Exprs over the product input `α × β × γ × δ`, with the
  pointwise equivalence (`funcEq`). Mirrors `UdfPair3`. Strict carrier
  — see the scope note in `Raw.UDF`'s quaternary section. -/

structure UdfPair4 (α β γ δ ε : Type) where
  builtin : Expr (α × β × γ × δ) ε
  udf     : Expr (α × β × γ × δ) ε
  funcEq  : udf ≃ builtin

namespace UdfPair4

/-- Lift `UdfPair4` into `DFOp.withColumnUpdate` on `target_name`. -/
theorem rewriteWithColumnUpdate
    {α β γ δ ε τ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair4 α β γ δ ε)
    (target_name in_name1 in_name2 in_name3 in_name4 : ColName)
    [finder : FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [FindCol RowSchema in_name3 γ] [FindCol RowSchema in_name4 δ]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (Schema.replaceAt finder.proof ε)).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          p.builtin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          p.udf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_withColumnUpdate4_of_funcEq target_name in_name1 in_name2
    in_name3 in_name4 p.funcEq pre post input

/-- Lift `UdfPair4 _ _ _ _ Bool` into `DFOp.filter`. -/
theorem rewriteFilter
    {α β γ δ : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair4 α β γ δ Bool)
    (in_name1 in_name2 in_name3 in_name4 : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [FindCol RowSchema in_name3 γ] [FindCol RowSchema in_name4 δ]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          p.builtin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          p.udf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_filter4_of_funcEq in_name1 in_name2 in_name3 in_name4
    p.funcEq pre post input

/-- Lift `UdfPair4` into `DFOp.withColumnAdd`. -/
theorem rewriteWithColumnAdd
    {α β γ δ ε : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair4 α β γ δ ε)
    (in_name1 in_name2 in_name3 in_name4 out_name : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [FindCol RowSchema in_name3 γ] [FindCol RowSchema in_name4 δ]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (RowSchema ⊕ [⟨out_name, ε⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          p.builtin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          p.udf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_withColumnAdd4_of_funcEq in_name1 in_name2 in_name3 in_name4
    out_name p.funcEq pre post input

/-- Lift `UdfPair4` into single-column-output `DFOp.select`. -/
theorem rewriteSelect
    {α β γ δ ε : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair4 α β γ δ ε)
    (in_name1 in_name2 in_name3 in_name4 out_name : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [FindCol RowSchema in_name3 γ] [FindCol RowSchema in_name4 δ]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat [⟨out_name, ε⟩]).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          p.builtin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          p.udf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_select4_of_funcEq in_name1 in_name2 in_name3 in_name4
    out_name p.funcEq pre post input

/-- Lift `UdfPair4` (with `[Ord ε]`) into single-key `DFOp.orderBy`. -/
theorem rewriteOrderBy
    {α β γ δ ε : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair4 α β γ δ ε)
    (in_name1 in_name2 in_name3 in_name4 : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [FindCol RowSchema in_name3 γ] [FindCol RowSchema in_name4 δ] [Ord ε]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          p.builtin) ascending]) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          p.udf) ascending]) Pipeline.nil +++ post) input :=
  UDF_rewrite_orderBy4_of_funcEq in_name1 in_name2 in_name3 in_name4
    p.funcEq ascending pre post input

/-- Lift `UdfPair4` (with decidable key Row) into single-key
    `DFOp.groupBy`. -/
theorem rewriteGroupBy
    {α β γ δ ε : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair4 α β γ δ ε)
    (in_name1 in_name2 in_name3 in_name4 out_name : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [FindCol RowSchema in_name3 γ] [FindCol RowSchema in_name4 δ]
    [DecidableEq (Row [⟨out_name, ε⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.grouped [⟨out_name, ε⟩] RowSchema).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          p.builtin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          p.udf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_groupBy4_of_funcEq in_name1 in_name2 in_name3 in_name4
    out_name p.funcEq pre post input

/-- Lift `UdfPair4` (with decidable key Row) into single-key
    `DFOp.dropDuplicates`. -/
theorem rewriteDropDuplicates
    {α β γ δ ε : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (p : UdfPair4 α β γ δ ε)
    (in_name1 in_name2 in_name3 in_name4 key_name : ColName)
    [FindCol RowSchema in_name1 α] [FindCol RowSchema in_name2 β]
    [FindCol RowSchema in_name3 γ] [FindCol RowSchema in_name4 δ]
    [DecidableEq (Row [⟨key_name, ε⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          p.builtin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          p.udf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_dropDuplicates4_of_funcEq in_name1 in_name2 in_name3 in_name4
    key_name p.funcEq pre post input

end UdfPair4

end LeanDBProof.PropertySkeleton.Bundle
