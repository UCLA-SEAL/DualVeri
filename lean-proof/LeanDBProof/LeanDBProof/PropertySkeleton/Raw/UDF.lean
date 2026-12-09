import LeanDBProof.PropertySkeleton.Raw.HOE
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof.PropertySkeleton.Raw
open LeanDBProof

/-! # UDF: UDF Counterpart Equivalence Rewrite (op-pair shape)

  Paper P2: `∀op : f_udf ≡ f_builtin ⟹ op(f_udf) ≡ op(f_builtin)`.

  Implementation policy (option (1)): the framework theorem takes a
  pair of DFOps that the caller has already arranged to differ only by
  the UDF↔builtin substitution, plus the proof that they are
  DFOp-equivalent. The Pipeline-level equation under any surrounding
  `pre +++ · +++ post` context follows from HOE.

  This keeps UDF strictly Pipeline-plumbing. All op-specific work
  (which `DFOp` constructor, how the column-level `funcEq` lifts to
  DFOp equivalence) lives at the call site — the catalog corollary
  states only the column-level `funcEq`, and the user combines it
  with a per-constructor congruence lemma from `Lemma/Pipeline.lean`
  to obtain `op_equiv`. -/

/-- **UDF framework theorem (op-pair shape).** Given two DFOps that
    the caller has shown to be DFOp-equivalent (typically by
    substituting the UDF version of an `Expr` for the builtin version
    inside the same constructor, then closing with the matching
    `DFOp_<ctor>_equiv_of_funext` lemma), the Pipeline-level equation
    holds inside any surrounding `pre +++ ... +++ post` context.

    The output `DataKind` is an implicit type parameter that is
    determined by the type of the op arguments, so `post`'s input
    type is fixed once an op is supplied. -/
theorem UDF_rewrite_op_pair
    {InputKind OutputKind : DataKind}
    {PreInput PostOutput : Type}
    (op_builtin op_udf : DFOp InputKind OutputKind)
    (op_equiv : op_builtin ≈ op_udf)
    (pre  : Pipeline PreInput InputKind.toType)
    (post : Pipeline OutputKind.toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp op_builtin Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp op_udf     Pipeline.nil +++ post)
          input := by
  apply HOE_rewrite_fragment
  exact consOp_equiv_of_DFOp_equiv op_equiv _

/-! ## Per-op UDF helpers (catalog-agnostic) + dispatch rule

  For a column-level catalog entry's pair `(e_builtin, e_udf : Expr α β)`
  and the pointwise `funcEq : e_udf ≃ e_builtin`,
  the UDF substitution lifts to a Pipeline-level rewrite equation
  under each canonical DFOp ctor whose slot type matches. The
  applicability per shape:

  ### Applicable ops (column-level Expr lift exists)

  | PySpark / Lean DFOp | Lean ctor invocation                                              | Applicability                            | Helper                                   |
  |---------------------|-------------------------------------------------------------------|------------------------------------------|------------------------------------------|
  | `withColumnUpdate`  | `DFOp.withColumnUpdate name (Expr.compose (Expr.byName n) e)`     | always (schema's column type replaced by `β`) | `UDF_rewrite_withColumnUpdate_of_funcEq` |
  | `filter`            | `DFOp.filter (Expr.compose (Expr.byName n) e)`                    | iff `β = Bool`                           | `UDF_rewrite_filter_of_funcEq`           |
  | `withColumnAdd`     | `DFOp.withColumnAdd name (Expr.compose (Expr.byName n) e)`        | always                                   | `UDF_rewrite_withColumnAdd_of_funcEq`    |
  | `select`            | `DFOp.select (Expr.consRow out (compose byName e) nilRow)`        | always                                   | `UDF_rewrite_select_of_funcEq`           |
  | `orderBy`           | `DFOp.orderBy [SortKey.byExpr (compose byName e) asc]`            | always (with `[Ord β]`)                  | `UDF_rewrite_orderBy_of_funcEq`          |
  | `groupBy`           | `DFOp.groupBy (Expr.consRow out (compose byName e) nilRow)`       | always (with key-row `DecidableEq`)      | `UDF_rewrite_groupBy_of_funcEq`          |
  | `dropDuplicates`    | `DFOp.dropDuplicates (Expr.consRow key (compose byName e) nilRow)` | always (with key-row `DecidableEq`)     | `UDF_rewrite_dropDuplicates_of_funcEq`   |

  Helper names mirror the `DFOp` constructor name 1-to-1
  (`UDF_rewrite_<DFOp ctor>_of_funcEq`), so the dispatch label is
  always the PySpark / Lean op name of the slot the column-level
  Expr is being lifted into.

  ### N/A ops (no column-level Expr lift)

  These DFOp ctors are deliberately excluded from the dispatch rule.
  They either have no `Expr` slot to substitute into, or the slot's
  type / list shape makes a single-Expr lift either degenerate (same
  as another ctor) or off-layer.

  | ctor             | reason                                                                                                                                |
  |------------------|---------------------------------------------------------------------------------------------------------------------------------------|
  | `distinct`       | no `Expr` slot (whole-row decidable equality)                                                                                         |
  | `limit n`        | no `Expr` slot                                                                                                                        |
  | `offset n`       | no `Expr` slot                                                                                                                        |
  | `summary rows`   | no `Expr` slot; output is a fixed constant Database, input is ignored                                                                 |
  | `agg aggregator` | aggregator slot is `Expr (Database RS) (Row AS)`; column-level scalar substitution inside the aggregator is the Decomp layer, not UDF    |
  | `melt …`         | `valueCols : List (ColName × Expr ...)` slot. A 1-entry lift collapses to `withColumnAdd` (no explosion); a multi-entry lift is not a single-Expr substitution. `extractId : Row→Row` slot also has the wrong shape for a scalar `Expr InCol OutCol`. |
  -/

/-- UDF rewrite for in-place column update (any `InCol`/`OutCol` —
    `OutCol` need not equal `InCol`; the schema's column type is
    replaced in place by `OutCol`). Uses `DFOp.withColumnUpdate` with
    the column-level Expr composed with `Expr.byName col_name` to
    read the named cell. -/
theorem UDF_rewrite_withColumnUpdate_of_funcEq
    {InCol OutCol : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name InCol]
    {e_builtin e_udf : Expr InCol OutCol}
    (funcEq : e_udf ≃ e_builtin)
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
          (Expr.compose (Expr.byName col_name) e_builtin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          (Expr.compose (Expr.byName col_name) e_udf))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair
    (DFOp.withColumnUpdate col_name
      (Expr.compose (Expr.byName col_name) e_builtin))
    (DFOp.withColumnUpdate col_name
      (Expr.compose (Expr.byName col_name) e_udf))
    (DFOp_withColumnUpdate_equiv_of_funext col_name (fun row => by
      show (runExpr (Expr.byName col_name) row).bind (runExpr e_builtin)
         = (runExpr (Expr.byName col_name) row).bind (runExpr e_udf)
      cases h : runExpr (Expr.byName col_name) row with
      | none   => rfl
      | some x => simp [Option.bind, funcEq x]))
    pre post input

/-- UDF rewrite for filter-by-column Bool predicate (`β = Bool`). Uses
    `DFOp.filter` with `Expr.compose (Expr.byName in_name) e`. -/
theorem UDF_rewrite_filter_of_funcEq
    {InCol : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name InCol]
    {e_builtin e_udf : Expr InCol Bool}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose (Expr.byName in_name) e_builtin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose (Expr.byName in_name) e_udf))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair
    (DFOp.filter (Expr.compose (Expr.byName in_name) e_builtin))
    (DFOp.filter (Expr.compose (Expr.byName in_name) e_udf))
    (DFOp_filter_equiv_of_funext (fun row => by
      show (runExpr (Expr.byName in_name) row).bind (runExpr e_builtin)
         = (runExpr (Expr.byName in_name) row).bind (runExpr e_udf)
      cases runExpr (Expr.byName in_name) row with
      | none   => rfl
      | some x => simp [Option.bind, funcEq x]))
    pre post input

/-- UDF rewrite for append-new-column from a single source column
    (any `α β`). Uses `DFOp.withColumnAdd` with `Expr.compose
    (Expr.byName in_name) e`. -/
theorem UDF_rewrite_withColumnAdd_of_funcEq
    {InCol OutCol : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name InCol]
    {e_builtin e_udf : Expr InCol OutCol}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (RowSchema ⊕ [⟨out_name, OutCol⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (Expr.compose (Expr.byName in_name) e_builtin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (Expr.compose (Expr.byName in_name) e_udf))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair
    (DFOp.withColumnAdd out_name
      (Expr.compose (Expr.byName in_name) e_builtin))
    (DFOp.withColumnAdd out_name
      (Expr.compose (Expr.byName in_name) e_udf))
    (DFOp_withColumnAdd_equiv_of_funext out_name (fun row => by
      show (runExpr (Expr.byName in_name) row).bind (runExpr e_builtin)
         = (runExpr (Expr.byName in_name) row).bind (runExpr e_udf)
      cases runExpr (Expr.byName in_name) row with
      | none   => rfl
      | some x => simp [Option.bind, funcEq x]))
    pre post input

/-- UDF rewrite for column-level Expr lifted into a 1-cell row
    projection (`DFOp.select`). Output schema collapses to the single
    column `[⟨out_name, OutCol⟩]`; existing input columns are dropped.
    Distinct from `withColumnAdd` (which preserves the input schema
    and appends); matches PySpark `df.select(F.f(col).alias(out))`. -/
theorem UDF_rewrite_select_of_funcEq
    {InCol OutCol : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name InCol]
    {e_builtin e_udf : Expr InCol OutCol}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat [⟨out_name, OutCol⟩]).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) e_builtin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) e_udf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair
    (DFOp.select (Expr.consRow out_name
      (Expr.compose (Expr.byName in_name) e_builtin) Expr.nilRow))
    (DFOp.select (Expr.consRow out_name
      (Expr.compose (Expr.byName in_name) e_udf) Expr.nilRow))
    (DFOp_select_equiv_of_funext (fun row => by
      have hbind :
          (runExpr (Expr.byName in_name) row).bind (runExpr e_builtin)
        = (runExpr (Expr.byName in_name) row).bind (runExpr e_udf) := by
        cases runExpr (Expr.byName in_name) row with
        | none   => rfl
        | some x => simp [Option.bind, funcEq x]
      show some (((runExpr (Expr.byName in_name) row).bind (runExpr e_builtin), ())
                 : Row [⟨out_name, OutCol⟩])
         = some (((runExpr (Expr.byName in_name) row).bind (runExpr e_udf), ())
                 : Row [⟨out_name, OutCol⟩])
      rw [hbind]))
    pre post input

/-- UDF rewrite for sort-by single-column key (needs `[Ord β]`). Uses
    `DFOp.orderBy` with a single inline `SortKey.byExpr`. -/
theorem UDF_rewrite_orderBy_of_funcEq
    {InCol KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name InCol] [Ord KeyType]
    {e_builtin e_udf : Expr InCol KeyType}
    (funcEq : e_udf ≃ e_builtin)
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose (Expr.byName in_name) e_builtin) ascending])
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose (Expr.byName in_name) e_udf) ascending])
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair
    (DFOp.orderBy [SortKey.byExpr
      (Expr.compose (Expr.byName in_name) e_builtin) ascending])
    (DFOp.orderBy [SortKey.byExpr
      (Expr.compose (Expr.byName in_name) e_udf) ascending])
    (DFOp_orderBy_equiv_of_funext (fun r1 r2 => by
      have hcomp :
          Expr.compose (Expr.byName (RowSchema := RowSchema) in_name)
            e_builtin
          ≃ Expr.compose (Expr.byName in_name) e_udf := by
        intro row
        show (runExpr (Expr.byName (RowSchema := RowSchema) in_name) row).bind
                (runExpr e_builtin)
           = (runExpr (Expr.byName (RowSchema := RowSchema) in_name) row).bind
                (runExpr e_udf)
        cases runExpr (Expr.byName (RowSchema := RowSchema) in_name) row with
        | none   => rfl
        | some x => simp [Option.bind, funcEq x]
      simp only [SortKey.lexCompare, SortKey.byExpr, hcomp r1, hcomp r2]))
    pre post input

/-- UDF rewrite for group-by single-column key (needs decidable key Row).
    Uses `DFOp.groupBy` with a 1-cell key row built via `Expr.consRow`. -/
theorem UDF_rewrite_groupBy_of_funcEq
    {InCol KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name InCol]
    [DecidableEq (Row [⟨out_name, KeyType⟩])]
    {e_builtin e_udf : Expr InCol KeyType}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.grouped [⟨out_name, KeyType⟩] RowSchema).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) e_builtin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) e_udf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair
    (DFOp.groupBy (Expr.consRow out_name
      (Expr.compose (Expr.byName in_name) e_builtin) Expr.nilRow))
    (DFOp.groupBy (Expr.consRow out_name
      (Expr.compose (Expr.byName in_name) e_udf) Expr.nilRow))
    (DFOp_groupBy_equiv_of_funext (fun row => by
      have hbind :
          (runExpr (Expr.byName in_name) row).bind (runExpr e_builtin)
        = (runExpr (Expr.byName in_name) row).bind (runExpr e_udf) := by
        cases runExpr (Expr.byName in_name) row with
        | none   => rfl
        | some x => simp [Option.bind, funcEq x]
      show some (((runExpr (Expr.byName in_name) row).bind (runExpr e_builtin), ())
                 : Row [⟨out_name, KeyType⟩])
         = some (((runExpr (Expr.byName in_name) row).bind (runExpr e_udf), ())
                 : Row [⟨out_name, KeyType⟩])
      rw [hbind]))
    pre post input

/-- UDF rewrite for distinct-on single-column key (needs decidable key Row).
    Uses `DFOp.dropDuplicates` with a 1-cell key row. -/
theorem UDF_rewrite_dropDuplicates_of_funcEq
    {InCol KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name InCol]
    [DecidableEq (Row [⟨key_name, KeyType⟩])]
    {e_builtin e_udf : Expr InCol KeyType}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          (Expr.compose (Expr.byName in_name) e_builtin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          (Expr.compose (Expr.byName in_name) e_udf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair
    (DFOp.dropDuplicates (Expr.consRow key_name
      (Expr.compose (Expr.byName in_name) e_builtin) Expr.nilRow))
    (DFOp.dropDuplicates (Expr.consRow key_name
      (Expr.compose (Expr.byName in_name) e_udf) Expr.nilRow))
    (DFOp_dropDuplicates_equiv_of_funext (fun row => by
      have hbind :
          (runExpr (Expr.byName in_name) row).bind (runExpr e_builtin)
        = (runExpr (Expr.byName in_name) row).bind (runExpr e_udf) := by
        cases runExpr (Expr.byName in_name) row with
        | none   => rfl
        | some x => simp [Option.bind, funcEq x]
      show some (((runExpr (Expr.byName in_name) row).bind (runExpr e_builtin), ())
                 : Row [⟨key_name, KeyType⟩])
         = some (((runExpr (Expr.byName in_name) row).bind (runExpr e_udf), ())
                 : Row [⟨key_name, KeyType⟩])
      rw [hbind]))
    pre post input

/-! ## Binary (two-column) UDF helpers + dispatch (product carrier)

  A binary catalog entry's pair `(e_builtin, e_udf : Expr (α × β) γ)`
  states its pointwise equivalence over the *product* input `α × β` —
  `funcEq : e_udf ≃ e_builtin` — independent
  of any schema. The lift reads two named columns into a product via
  `Expr.pair (Expr.byName c1) (Expr.byName c2)` and composes the op
  onto it, mirroring each single-input helper above one-to-one. The
  N/A table from the single-input section applies unchanged: only the
  arity of the column read grows from one to two. -/

/-- Shared lift: `funcEq` over the product input collapses the
    `Expr.pair` read followed by op composition to an `≃` between the
    composed row-level Exprs (stated in composed form so it unifies
    with each DFOp congruence lemma's slot Expr), reused by every
    helper. -/
private theorem UDF2_compose_funcEq
    {InCol1 InCol2 OutCol : Type} {RowSchema : Schema}
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    {e_builtin e_udf : Expr (InCol1 × InCol2) OutCol}
    (funcEq : e_udf ≃ e_builtin) :
    Expr.compose
        (Expr.pair (Expr.byName (RowSchema := RowSchema) in_name1)
          (Expr.byName in_name2)) e_builtin
      ≃ Expr.compose
        (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2)) e_udf := by
  intro row
  change (runExpr (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
            row).bind (runExpr e_builtin)
       = (runExpr (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
            row).bind (runExpr e_udf)
  cases runExpr (Expr.pair (Expr.byName (RowSchema := RowSchema) in_name1)
                           (Expr.byName (RowSchema := RowSchema) in_name2))
        row with
  | none   => rfl
  | some p => simp [Option.bind, funcEq p]

/-- Binary UDF rewrite for in-place column update. Reads `in_name1`
    and `in_name2`, pairs them, and writes the result into the
    existing column `target_name` (whose type is replaced by `OutCol`).
    `target_name` may coincide with one of the input columns. -/
theorem UDF_rewrite_withColumnUpdate2_of_funcEq
    {InCol1 InCol2 OutCol TargetType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (target_name in_name1 in_name2 : ColName)
    [finder : FindCol RowSchema target_name TargetType]
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    {e_builtin e_udf : Expr (InCol1 × InCol2) OutCol}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (Schema.replaceAt finder.proof OutCol)).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name
          (Expr.compose
            (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
            e_builtin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name
          (Expr.compose
            (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
            e_udf))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_withColumnUpdate_equiv_of_funext target_name
      (fun row => UDF2_compose_funcEq in_name1 in_name2 funcEq row))
    pre post input

/-- Binary UDF rewrite for filter-by-two-columns Bool predicate. -/
theorem UDF_rewrite_filter2_of_funcEq
    {InCol1 InCol2 : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    {e_builtin e_udf : Expr (InCol1 × InCol2) Bool}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          e_builtin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          e_udf))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_filter_equiv_of_funext
      (fun row => UDF2_compose_funcEq in_name1 in_name2 funcEq row))
    pre post input

/-- Binary UDF rewrite for append-new-column from two source columns. -/
theorem UDF_rewrite_withColumnAdd2_of_funcEq
    {InCol1 InCol2 OutCol : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    {e_builtin e_udf : Expr (InCol1 × InCol2) OutCol}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (RowSchema ⊕ [⟨out_name, OutCol⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          e_builtin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          e_udf))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_withColumnAdd_equiv_of_funext out_name
      (fun row => UDF2_compose_funcEq in_name1 in_name2 funcEq row))
    pre post input

/-- Binary UDF rewrite for two-column Expr lifted into a 1-cell row
    projection (`DFOp.select`). Output schema collapses to the single
    column `[⟨out_name, OutCol⟩]`. -/
theorem UDF_rewrite_select2_of_funcEq
    {InCol1 InCol2 OutCol : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    {e_builtin e_udf : Expr (InCol1 × InCol2) OutCol}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat [⟨out_name, OutCol⟩]).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          e_builtin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          e_udf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_select_equiv_of_funext (fun row => by
      change some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
            e_builtin) row, ()) : Row [⟨out_name, OutCol⟩])
           = some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
            e_udf) row, ()) : Row [⟨out_name, OutCol⟩])
      rw [UDF2_compose_funcEq in_name1 in_name2 funcEq row]))
    pre post input

/-- Binary UDF rewrite for sort-by two-column key (needs `[Ord γ]`). -/
theorem UDF_rewrite_orderBy2_of_funcEq
    {InCol1 InCol2 KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [Ord KeyType]
    {e_builtin e_udf : Expr (InCol1 × InCol2) KeyType}
    (funcEq : e_udf ≃ e_builtin)
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          e_builtin) ascending])
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          e_udf) ascending])
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_orderBy_equiv_of_funext (fun r1 r2 => by
      have hcomp :
          Expr.compose
            (Expr.pair (Expr.byName (RowSchema := RowSchema) in_name1)
              (Expr.byName in_name2))
            e_builtin
          ≃ Expr.compose
            (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
            e_udf :=
        UDF2_compose_funcEq in_name1 in_name2 funcEq
      simp only [SortKey.lexCompare, SortKey.byExpr, hcomp r1, hcomp r2]))
    pre post input

/-- Binary UDF rewrite for group-by two-column key (needs decidable
    key Row). -/
theorem UDF_rewrite_groupBy2_of_funcEq
    {InCol1 InCol2 KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [DecidableEq (Row [⟨out_name, KeyType⟩])]
    {e_builtin e_udf : Expr (InCol1 × InCol2) KeyType}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.grouped [⟨out_name, KeyType⟩] RowSchema).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          e_builtin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          e_udf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_groupBy_equiv_of_funext (fun row => by
      change some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
            e_builtin) row, ()) : Row [⟨out_name, KeyType⟩])
           = some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
            e_udf) row, ()) : Row [⟨out_name, KeyType⟩])
      rw [UDF2_compose_funcEq in_name1 in_name2 funcEq row]))
    pre post input

/-- Binary UDF rewrite for distinct-on two-column key (needs decidable
    key Row). -/
theorem UDF_rewrite_dropDuplicates2_of_funcEq
    {InCol1 InCol2 KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 key_name : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [DecidableEq (Row [⟨key_name, KeyType⟩])]
    {e_builtin e_udf : Expr (InCol1 × InCol2) KeyType}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          e_builtin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          e_udf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_dropDuplicates_equiv_of_funext (fun row => by
      change some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
            e_builtin) row, ()) : Row [⟨key_name, KeyType⟩])
           = some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
            e_udf) row, ()) : Row [⟨key_name, KeyType⟩])
      rw [UDF2_compose_funcEq in_name1 in_name2 funcEq row]))
    pre post input

/-! ## Ternary (three-column) UDF helpers + dispatch (product carrier)

  Exactly the binary family with the column read grown from a single
  `Expr.pair` to a nested `Expr.pair (byName c1) (Expr.pair (byName c2)
  (byName c3))`, so the product carrier is the right-associated
  `InCol1 × InCol2 × InCol3`. `funcEq` is stated over that product and
  is again schema-independent.

  Scope note: like the binary family, this carrier is *strict* — the
  nested `pair`'s `runExpr` binds each cell, so any null input
  collapses the whole read to `none` before the op runs. It therefore
  models only null-propagating ternary ops. The catalog's actual
  three-column entries (`double_greatest_na_n_aware_three_cols`,
  `int_nvl2_select_string_arms`, etc.) inspect per-argument nullness
  and are NOT covered here; faithfully modelling them needs an
  option-preserving carrier (`Option α × …`) and is deferred. -/

/-- Ternary analogue of `UDF2_compose_funcEq`: `funcEq` over the
    three-way product collapses the nested-`pair` read + op composition
    to an `≃` between the composed row-level Exprs. -/
private theorem UDF3_compose_funcEq
    {InCol1 InCol2 InCol3 OutCol : Type} {RowSchema : Schema}
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3) OutCol}
    (funcEq : e_udf ≃ e_builtin) :
    Expr.compose
        (Expr.pair (Expr.byName (RowSchema := RowSchema) in_name1)
          (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
        e_builtin
      ≃ Expr.compose
        (Expr.pair (Expr.byName in_name1)
          (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
        e_udf := by
  intro row
  change (runExpr (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
            row).bind (runExpr e_builtin)
       = (runExpr (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
            row).bind (runExpr e_udf)
  cases runExpr (Expr.pair (Expr.byName (RowSchema := RowSchema) in_name1)
            (Expr.pair (Expr.byName (RowSchema := RowSchema) in_name2)
                       (Expr.byName (RowSchema := RowSchema) in_name3)))
        row with
  | none   => rfl
  | some p => simp [Option.bind, funcEq p]

/-- Ternary UDF rewrite for in-place column update on `target_name`. -/
theorem UDF_rewrite_withColumnUpdate3_of_funcEq
    {InCol1 InCol2 InCol3 OutCol TargetType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (target_name in_name1 in_name2 in_name3 : ColName)
    [finder : FindCol RowSchema target_name TargetType]
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3) OutCol}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (Schema.replaceAt finder.proof OutCol)).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          e_builtin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          e_udf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_withColumnUpdate_equiv_of_funext target_name
      (fun row => UDF3_compose_funcEq in_name1 in_name2 in_name3 funcEq row))
    pre post input

/-- Ternary UDF rewrite for filter-by-three-columns Bool predicate. -/
theorem UDF_rewrite_filter3_of_funcEq
    {InCol1 InCol2 InCol3 : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3) Bool}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          e_builtin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          e_udf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_filter_equiv_of_funext
      (fun row => UDF3_compose_funcEq in_name1 in_name2 in_name3 funcEq row))
    pre post input

/-- Ternary UDF rewrite for append-new-column from three source columns. -/
theorem UDF_rewrite_withColumnAdd3_of_funcEq
    {InCol1 InCol2 InCol3 OutCol : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3) OutCol}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (RowSchema ⊕ [⟨out_name, OutCol⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          e_builtin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          e_udf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_withColumnAdd_equiv_of_funext out_name
      (fun row => UDF3_compose_funcEq in_name1 in_name2 in_name3 funcEq row))
    pre post input

/-- Ternary UDF rewrite for three-column Expr lifted into a 1-cell row
    projection (`DFOp.select`). -/
theorem UDF_rewrite_select3_of_funcEq
    {InCol1 InCol2 InCol3 OutCol : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3) OutCol}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat [⟨out_name, OutCol⟩]).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          e_builtin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          e_udf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_select_equiv_of_funext (fun row => by
      change some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1)
              (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
            e_builtin) row, ()) : Row [⟨out_name, OutCol⟩])
           = some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1)
              (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
            e_udf) row, ()) : Row [⟨out_name, OutCol⟩])
      rw [UDF3_compose_funcEq in_name1 in_name2 in_name3 funcEq row]))
    pre post input

/-- Ternary UDF rewrite for sort-by three-column key (needs `[Ord γ]`). -/
theorem UDF_rewrite_orderBy3_of_funcEq
    {InCol1 InCol2 InCol3 KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3] [Ord KeyType]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3) KeyType}
    (funcEq : e_udf ≃ e_builtin)
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          e_builtin) ascending]) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          e_udf) ascending]) Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_orderBy_equiv_of_funext (fun r1 r2 => by
      have hcomp :
          Expr.compose
            (Expr.pair (Expr.byName (RowSchema := RowSchema) in_name1)
              (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
            e_builtin
          ≃ Expr.compose
            (Expr.pair (Expr.byName in_name1)
              (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
            e_udf :=
        UDF3_compose_funcEq in_name1 in_name2 in_name3 funcEq
      simp only [SortKey.lexCompare, SortKey.byExpr, hcomp r1, hcomp r2]))
    pre post input

/-- Ternary UDF rewrite for group-by three-column key (needs decidable
    key Row). -/
theorem UDF_rewrite_groupBy3_of_funcEq
    {InCol1 InCol2 InCol3 KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3]
    [DecidableEq (Row [⟨out_name, KeyType⟩])]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3) KeyType}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.grouped [⟨out_name, KeyType⟩] RowSchema).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          e_builtin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          e_udf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_groupBy_equiv_of_funext (fun row => by
      change some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1)
              (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
            e_builtin) row, ()) : Row [⟨out_name, KeyType⟩])
           = some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1)
              (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
            e_udf) row, ()) : Row [⟨out_name, KeyType⟩])
      rw [UDF3_compose_funcEq in_name1 in_name2 in_name3 funcEq row]))
    pre post input

/-- Ternary UDF rewrite for distinct-on three-column key (needs
    decidable key Row). -/
theorem UDF_rewrite_dropDuplicates3_of_funcEq
    {InCol1 InCol2 InCol3 KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 key_name : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3]
    [DecidableEq (Row [⟨key_name, KeyType⟩])]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3) KeyType}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          e_builtin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          e_udf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_dropDuplicates_equiv_of_funext (fun row => by
      change some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1)
              (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
            e_builtin) row, ()) : Row [⟨key_name, KeyType⟩])
           = some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1)
              (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
            e_udf) row, ()) : Row [⟨key_name, KeyType⟩])
      rw [UDF3_compose_funcEq in_name1 in_name2 in_name3 funcEq row]))
    pre post input

/-! ## Quaternary (four-column) UDF helpers + dispatch (product carrier)

  The ternary family with one more column read: the nested `Expr.pair`
  grows to `Expr.pair (byName c1) (Expr.pair (byName c2) (Expr.pair
  (byName c3) (byName c4)))`, so the product carrier is the
  right-associated `InCol1 × InCol2 × InCol3 × InCol4`. `funcEq` is
  stated over that product and is again schema-independent.

  Scope note: identical to the ternary carrier — this read is *strict*,
  so any null input collapses the whole read to `none` before the op
  runs. It models only null-propagating four-column ops; per-argument
  null-aware entries need an option-preserving carrier and are
  deferred. -/

/-- Quaternary analogue of `UDF3_compose_funcEq`: `funcEq` over the
    four-way product collapses the nested-`pair` read + op composition
    to an `≃` between the composed row-level Exprs. -/
private theorem UDF4_compose_funcEq
    {InCol1 InCol2 InCol3 InCol4 OutCol : Type} {RowSchema : Schema}
    (in_name1 in_name2 in_name3 in_name4 : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3] [FindCol RowSchema in_name4 InCol4]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3 × InCol4) OutCol}
    (funcEq : e_udf ≃ e_builtin) :
    Expr.compose
        (Expr.pair (Expr.byName (RowSchema := RowSchema) in_name1)
          (Expr.pair (Expr.byName in_name2)
            (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
        e_builtin
      ≃ Expr.compose
        (Expr.pair (Expr.byName in_name1)
          (Expr.pair (Expr.byName in_name2)
            (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
        e_udf := by
  intro row
  change (runExpr (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
            row).bind (runExpr e_builtin)
       = (runExpr (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
            row).bind (runExpr e_udf)
  cases runExpr (Expr.pair (Expr.byName (RowSchema := RowSchema) in_name1)
            (Expr.pair (Expr.byName (RowSchema := RowSchema) in_name2)
              (Expr.pair (Expr.byName (RowSchema := RowSchema) in_name3)
                         (Expr.byName (RowSchema := RowSchema) in_name4))))
        row with
  | none   => rfl
  | some p => simp [Option.bind, funcEq p]

/-- Quaternary UDF rewrite for in-place column update on `target_name`. -/
theorem UDF_rewrite_withColumnUpdate4_of_funcEq
    {InCol1 InCol2 InCol3 InCol4 OutCol TargetType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (target_name in_name1 in_name2 in_name3 in_name4 : ColName)
    [finder : FindCol RowSchema target_name TargetType]
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3] [FindCol RowSchema in_name4 InCol4]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3 × InCol4) OutCol}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (Schema.replaceAt finder.proof OutCol)).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          e_builtin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          e_udf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_withColumnUpdate_equiv_of_funext target_name
      (fun row => UDF4_compose_funcEq in_name1 in_name2 in_name3 in_name4
        funcEq row))
    pre post input

/-- Quaternary UDF rewrite for filter-by-four-columns Bool predicate. -/
theorem UDF_rewrite_filter4_of_funcEq
    {InCol1 InCol2 InCol3 InCol4 : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 in_name4 : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3] [FindCol RowSchema in_name4 InCol4]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3 × InCol4) Bool}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          e_builtin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          e_udf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_filter_equiv_of_funext
      (fun row => UDF4_compose_funcEq in_name1 in_name2 in_name3 in_name4
        funcEq row))
    pre post input

/-- Quaternary UDF rewrite for append-new-column from four source
    columns. -/
theorem UDF_rewrite_withColumnAdd4_of_funcEq
    {InCol1 InCol2 InCol3 InCol4 OutCol : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 in_name4 out_name : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3] [FindCol RowSchema in_name4 InCol4]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3 × InCol4) OutCol}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (RowSchema ⊕ [⟨out_name, OutCol⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          e_builtin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          e_udf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_withColumnAdd_equiv_of_funext out_name
      (fun row => UDF4_compose_funcEq in_name1 in_name2 in_name3 in_name4
        funcEq row))
    pre post input

/-- Quaternary UDF rewrite for four-column Expr lifted into a 1-cell row
    projection (`DFOp.select`). -/
theorem UDF_rewrite_select4_of_funcEq
    {InCol1 InCol2 InCol3 InCol4 OutCol : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 in_name4 out_name : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3] [FindCol RowSchema in_name4 InCol4]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3 × InCol4) OutCol}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat [⟨out_name, OutCol⟩]).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          e_builtin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          e_udf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_select_equiv_of_funext (fun row => by
      change some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1)
              (Expr.pair (Expr.byName in_name2)
                (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
            e_builtin) row, ()) : Row [⟨out_name, OutCol⟩])
           = some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1)
              (Expr.pair (Expr.byName in_name2)
                (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
            e_udf) row, ()) : Row [⟨out_name, OutCol⟩])
      rw [UDF4_compose_funcEq in_name1 in_name2 in_name3 in_name4 funcEq row]))
    pre post input

/-- Quaternary UDF rewrite for sort-by four-column key (needs `[Ord δ]`). -/
theorem UDF_rewrite_orderBy4_of_funcEq
    {InCol1 InCol2 InCol3 InCol4 KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 in_name4 : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3] [FindCol RowSchema in_name4 InCol4]
    [Ord KeyType]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3 × InCol4) KeyType}
    (funcEq : e_udf ≃ e_builtin)
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          e_builtin) ascending]) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          e_udf) ascending]) Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_orderBy_equiv_of_funext (fun r1 r2 => by
      have hcomp :
          Expr.compose
            (Expr.pair (Expr.byName (RowSchema := RowSchema) in_name1)
              (Expr.pair (Expr.byName in_name2)
                (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
            e_builtin
          ≃ Expr.compose
            (Expr.pair (Expr.byName in_name1)
              (Expr.pair (Expr.byName in_name2)
                (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
            e_udf :=
        UDF4_compose_funcEq in_name1 in_name2 in_name3 in_name4 funcEq
      simp only [SortKey.lexCompare, SortKey.byExpr, hcomp r1, hcomp r2]))
    pre post input

/-- Quaternary UDF rewrite for group-by four-column key (needs decidable
    key Row). -/
theorem UDF_rewrite_groupBy4_of_funcEq
    {InCol1 InCol2 InCol3 InCol4 KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 in_name4 out_name : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3] [FindCol RowSchema in_name4 InCol4]
    [DecidableEq (Row [⟨out_name, KeyType⟩])]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3 × InCol4) KeyType}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.grouped [⟨out_name, KeyType⟩] RowSchema).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          e_builtin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          e_udf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_groupBy_equiv_of_funext (fun row => by
      change some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1)
              (Expr.pair (Expr.byName in_name2)
                (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
            e_builtin) row, ()) : Row [⟨out_name, KeyType⟩])
           = some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1)
              (Expr.pair (Expr.byName in_name2)
                (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
            e_udf) row, ()) : Row [⟨out_name, KeyType⟩])
      rw [UDF4_compose_funcEq in_name1 in_name2 in_name3 in_name4 funcEq row]))
    pre post input

/-- Quaternary UDF rewrite for distinct-on four-column key (needs
    decidable key Row). -/
theorem UDF_rewrite_dropDuplicates4_of_funcEq
    {InCol1 InCol2 InCol3 InCol4 KeyType : Type} {RowSchema : Schema}
    {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 in_name4 key_name : ColName)
    [FindCol RowSchema in_name1 InCol1] [FindCol RowSchema in_name2 InCol2]
    [FindCol RowSchema in_name3 InCol3] [FindCol RowSchema in_name4 InCol4]
    [DecidableEq (Row [⟨key_name, KeyType⟩])]
    {e_builtin e_udf : Expr (InCol1 × InCol2 × InCol3 × InCol4) KeyType}
    (funcEq : e_udf ≃ e_builtin)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          e_builtin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2)
              (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
          e_udf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_dropDuplicates_equiv_of_funext (fun row => by
      change some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1)
              (Expr.pair (Expr.byName in_name2)
                (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
            e_builtin) row, ()) : Row [⟨key_name, KeyType⟩])
           = some ((runExpr (Expr.compose
            (Expr.pair (Expr.byName in_name1)
              (Expr.pair (Expr.byName in_name2)
                (Expr.pair (Expr.byName in_name3) (Expr.byName in_name4))))
            e_udf) row, ()) : Row [⟨key_name, KeyType⟩])
      rw [UDF4_compose_funcEq in_name1 in_name2 in_name3 in_name4 funcEq row]))
    pre post input

end LeanDBProof.PropertySkeleton.Raw
