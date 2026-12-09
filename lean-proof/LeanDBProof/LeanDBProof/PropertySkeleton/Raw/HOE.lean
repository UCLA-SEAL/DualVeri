import LeanDBProof.Basic
import LeanDBProof.Lemma

namespace LeanDBProof.PropertySkeleton.Raw
open LeanDBProof

/-! # HOE: Pipeline fragment replacement

  Equivalent Pipeline fragments can be substituted inside any context
  (`pre +++ · +++ post`). Pipeline equivalence lifts compositionally.

  Concrete column-expression equivalences are typically proven at the
  Expr level and lifted into Pipeline contexts via this theorem combined
  with the per-DFOp congruence lemmas in `Lemma`.
-/

theorem HOE_rewrite_fragment
    {PreInput MidIn MidOut PostOutput : Type}
    {mid midAlt : Pipeline MidIn MidOut}
    (pre : Pipeline PreInput MidIn) (post : Pipeline MidOut PostOutput)
    (input : PreInput) (midEquiv : mid ≋ midAlt) :
    runPipeline (pre +++ mid +++ post) input
      = runPipeline (pre +++ midAlt +++ post) input := by
  simp only [runPipeline_append]
  rw [midEquiv (runPipeline pre input)]

/-- **HOE framework theorem (op-pair shape).** Given two DFOps that the
    caller has shown to be DFOp-equivalent (typically by substituting
    one side of an `Expr` pair for the other inside the same
    constructor, then closing with the matching
    `DFOp_<ctor>_equiv_of_funext` lemma), the Pipeline-level equation
    holds inside any surrounding `pre +++ ... +++ post` context. -/
theorem HOE_rewrite_op_pair
    {InputKind OutputKind : DataKind}
    {PreInput PostOutput : Type}
    (op_lhs op_rhs : DFOp InputKind OutputKind)
    (op_equiv : op_lhs ≈ op_rhs)
    (pre  : Pipeline PreInput InputKind.toType)
    (post : Pipeline OutputKind.toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp op_lhs Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp op_rhs Pipeline.nil +++ post)
          input := by
  apply HOE_rewrite_fragment
  exact consOp_equiv_of_DFOp_equiv op_equiv _

/-! ## Per-op HOE helpers (catalog-agnostic) + dispatch rule

  For a column-level catalog entry's pair `(e_lhs, e_rhs : Expr α β)` —
  both built from `Expr` constructors only (no `Expr.udf`; both sides
  are Spark builtins) — and the pointwise
  `funcEq : e_lhs ≃ e_rhs`, the rewrite lifts
  to a Pipeline-level equation under each canonical DFOp ctor whose
  slot type matches. The applicability per shape:

  - `withColumnUpdate` — always (schema's column type replaced by `β`)
  - `filter`           — iff `β = Bool`
  - `withColumnAdd`    — always
  - `select`           — always
  - `orderBy`          — always (with `[Ord β]`)
  - `groupBy`          — always (with key-row `DecidableEq`)
  - `dropDuplicates`   — always (with key-row `DecidableEq`)

  Helper names mirror the `DFOp` constructor name 1-to-1
  (`HOE_rewrite_<DFOp ctor>_of_funcEq`). The statement direction is
  `lhs`-pipeline = `rhs`-pipeline, matching the catalog's
  `funcEq : e_lhs ≃ e_rhs` orientation. -/

/-- HOE rewrite for in-place single-column update. -/
theorem HOE_rewrite_withColumnUpdate_of_funcEq
    {InCol OutCol : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name InCol]
    {e_lhs e_rhs : Expr InCol OutCol}
    (funcEq : e_lhs ≃ e_rhs)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat
                (Schema.replaceAt (FindCol.proof
                  (RowSchema := RowSchema) (name := col_name)
                  (ColType := InCol)) OutCol)).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          (Expr.compose (Expr.byName col_name) e_lhs))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          (Expr.compose (Expr.byName col_name) e_rhs))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_op_pair
    (DFOp.withColumnUpdate col_name
      (Expr.compose (Expr.byName col_name) e_lhs))
    (DFOp.withColumnUpdate col_name
      (Expr.compose (Expr.byName col_name) e_rhs))
    (DFOp_withColumnUpdate_equiv_of_funext col_name (fun row => by
      change (runExpr (Expr.byName col_name) row).bind (runExpr e_lhs)
         = (runExpr (Expr.byName col_name) row).bind (runExpr e_rhs)
      cases runExpr (Expr.byName col_name) row with
      | none   => rfl
      | some x => simp [Option.bind, funcEq x]))
    pre post input

/-- HOE rewrite for filter-by-column Bool predicate (`β = Bool`). -/
theorem HOE_rewrite_filter_of_funcEq
    {InCol : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name InCol]
    {e_lhs e_rhs : Expr InCol Bool}
    (funcEq : e_lhs ≃ e_rhs)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose (Expr.byName in_name) e_lhs))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose (Expr.byName in_name) e_rhs))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_op_pair
    (DFOp.filter (Expr.compose (Expr.byName in_name) e_lhs))
    (DFOp.filter (Expr.compose (Expr.byName in_name) e_rhs))
    (DFOp_filter_equiv_of_funext (fun row => by
      change (runExpr (Expr.byName in_name) row).bind (runExpr e_lhs)
         = (runExpr (Expr.byName in_name) row).bind (runExpr e_rhs)
      cases runExpr (Expr.byName in_name) row with
      | none   => rfl
      | some x => simp [Option.bind, funcEq x]))
    pre post input

/-- HOE rewrite for append-new-column from a single source column. -/
theorem HOE_rewrite_withColumnAdd_of_funcEq
    {InCol OutCol : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name InCol]
    {e_lhs e_rhs : Expr InCol OutCol}
    (funcEq : e_lhs ≃ e_rhs)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (RowSchema ⊕ [⟨out_name, OutCol⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (Expr.compose (Expr.byName in_name) e_lhs))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (Expr.compose (Expr.byName in_name) e_rhs))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_op_pair
    (DFOp.withColumnAdd out_name
      (Expr.compose (Expr.byName in_name) e_lhs))
    (DFOp.withColumnAdd out_name
      (Expr.compose (Expr.byName in_name) e_rhs))
    (DFOp_withColumnAdd_equiv_of_funext out_name (fun row => by
      change (runExpr (Expr.byName in_name) row).bind (runExpr e_lhs)
         = (runExpr (Expr.byName in_name) row).bind (runExpr e_rhs)
      cases runExpr (Expr.byName in_name) row with
      | none   => rfl
      | some x => simp [Option.bind, funcEq x]))
    pre post input

/-- HOE rewrite for single-column-output select. -/
theorem HOE_rewrite_select_of_funcEq
    {InCol OutCol : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name InCol]
    {e_lhs e_rhs : Expr InCol OutCol}
    (funcEq : e_lhs ≃ e_rhs)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat [⟨out_name, OutCol⟩]).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) e_lhs) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) e_rhs) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_op_pair
    (DFOp.select (Expr.consRow out_name
      (Expr.compose (Expr.byName in_name) e_lhs) Expr.nilRow))
    (DFOp.select (Expr.consRow out_name
      (Expr.compose (Expr.byName in_name) e_rhs) Expr.nilRow))
    (DFOp_select_equiv_of_funext (fun row => by
      have hbind :
          (runExpr (Expr.byName in_name) row).bind (runExpr e_lhs)
        = (runExpr (Expr.byName in_name) row).bind (runExpr e_rhs) := by
        cases runExpr (Expr.byName in_name) row with
        | none   => rfl
        | some x => simp [Option.bind, funcEq x]
      change some
            (((runExpr (Expr.byName in_name) row).bind (runExpr e_lhs), ())
              : Row [⟨out_name, OutCol⟩])
         = some
            (((runExpr (Expr.byName in_name) row).bind (runExpr e_rhs), ())
              : Row [⟨out_name, OutCol⟩])
      rw [hbind]))
    pre post input

/-- HOE rewrite for sort-by single-column key (needs `[Ord β]`). -/
theorem HOE_rewrite_orderBy_of_funcEq
    {InCol KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name InCol] [Ord KeyType]
    {e_lhs e_rhs : Expr InCol KeyType}
    (funcEq : e_lhs ≃ e_rhs)
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose (Expr.byName in_name) e_lhs) ascending])
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose (Expr.byName in_name) e_rhs) ascending])
        Pipeline.nil +++ post) input :=
  HOE_rewrite_op_pair
    (DFOp.orderBy [SortKey.byExpr
      (Expr.compose (Expr.byName in_name) e_lhs) ascending])
    (DFOp.orderBy [SortKey.byExpr
      (Expr.compose (Expr.byName in_name) e_rhs) ascending])
    (DFOp_orderBy_equiv_of_funext (fun r1 r2 => by
      have hcomp :
          Expr.compose (Expr.byName (RowSchema := RowSchema) in_name) e_lhs
          ≃ Expr.compose (Expr.byName in_name) e_rhs := by
        intro row
        change (runExpr (Expr.byName (RowSchema := RowSchema) in_name)
                  row).bind (runExpr e_lhs)
           = (runExpr (Expr.byName (RowSchema := RowSchema) in_name)
                  row).bind (runExpr e_rhs)
        cases runExpr (Expr.byName (RowSchema := RowSchema) in_name) row with
        | none   => rfl
        | some x => simp [Option.bind, funcEq x]
      simp only [SortKey.lexCompare, SortKey.byExpr, hcomp r1, hcomp r2]))
    pre post input

/-- HOE rewrite for group-by single-column key (needs decidable key
    Row). -/
theorem HOE_rewrite_groupBy_of_funcEq
    {InCol KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name InCol]
    [DecidableEq (Row [⟨out_name, KeyType⟩])]
    {e_lhs e_rhs : Expr InCol KeyType}
    (funcEq : e_lhs ≃ e_rhs)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.grouped [⟨out_name, KeyType⟩] RowSchema).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) e_lhs) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) e_rhs) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_op_pair
    (DFOp.groupBy (Expr.consRow out_name
      (Expr.compose (Expr.byName in_name) e_lhs) Expr.nilRow))
    (DFOp.groupBy (Expr.consRow out_name
      (Expr.compose (Expr.byName in_name) e_rhs) Expr.nilRow))
    (DFOp_groupBy_equiv_of_funext (fun row => by
      have hbind :
          (runExpr (Expr.byName in_name) row).bind (runExpr e_lhs)
        = (runExpr (Expr.byName in_name) row).bind (runExpr e_rhs) := by
        cases runExpr (Expr.byName in_name) row with
        | none   => rfl
        | some x => simp [Option.bind, funcEq x]
      change some
            (((runExpr (Expr.byName in_name) row).bind (runExpr e_lhs), ())
              : Row [⟨out_name, KeyType⟩])
         = some
            (((runExpr (Expr.byName in_name) row).bind (runExpr e_rhs), ())
              : Row [⟨out_name, KeyType⟩])
      rw [hbind]))
    pre post input

/-- HOE rewrite for distinct-on single-column key (needs decidable key
    Row). -/
theorem HOE_rewrite_dropDuplicates_of_funcEq
    {InCol KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name InCol]
    [DecidableEq (Row [⟨key_name, KeyType⟩])]
    {e_lhs e_rhs : Expr InCol KeyType}
    (funcEq : e_lhs ≃ e_rhs)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          (Expr.compose (Expr.byName in_name) e_lhs) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          (Expr.compose (Expr.byName in_name) e_rhs) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  HOE_rewrite_op_pair
    (DFOp.dropDuplicates (Expr.consRow key_name
      (Expr.compose (Expr.byName in_name) e_lhs) Expr.nilRow))
    (DFOp.dropDuplicates (Expr.consRow key_name
      (Expr.compose (Expr.byName in_name) e_rhs) Expr.nilRow))
    (DFOp_dropDuplicates_equiv_of_funext (fun row => by
      have hbind :
          (runExpr (Expr.byName in_name) row).bind (runExpr e_lhs)
        = (runExpr (Expr.byName in_name) row).bind (runExpr e_rhs) := by
        cases runExpr (Expr.byName in_name) row with
        | none   => rfl
        | some x => simp [Option.bind, funcEq x]
      change some
            (((runExpr (Expr.byName in_name) row).bind (runExpr e_lhs), ())
              : Row [⟨key_name, KeyType⟩])
         = some
            (((runExpr (Expr.byName in_name) row).bind (runExpr e_rhs), ())
              : Row [⟨key_name, KeyType⟩])
      rw [hbind]))
    pre post input

end LeanDBProof.PropertySkeleton.Raw
