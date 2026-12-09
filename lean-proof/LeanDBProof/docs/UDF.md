# UDF — UDF Counterpart Equivalence Rewrite

## What UDF is

UDF's meta-theorem [`UDF_rewrite_function`](../LeanDBProof/PropertySkeleton/UDF.lean) says: if a row-level UDF `f_udf : Row R → Row R'` and a row-level builtin `Expr (Row R) (Row R')` agree pointwise on every row, the two `DFOp.transform` fragments that apply them produce identical pipelines. Column-level → row-level lifting is handled separately by `Row.transformAtColByName_eq_of_funcEq` / `Row.appendColByName_eq_of_funcEq` (in [`Lemma/Pipeline.lean`](../LeanDBProof/Lemma/Pipeline.lean)) before UDF lifts the result into pipeline context.

The meta-theorem is **shape-neutral**: a single `UDF_rewrite_function` covers every row-level transform shape:

- **Same-type (in-place column update)** — `R' = R`. The column being transformed keeps its type.
- **Type-changing (column add)** — `R' = R ⊕ [⟨out_name, _⟩]`. The transform reads one column, computes a new value of a possibly different type, and appends it as a fresh column.

The signature:

```lean
theorem UDF_rewrite_function
    {PreInput PostOutput : Type} {RowSchema RowSchema' : Schema}
    (udf_name : String)
    (f_udf : Row RowSchema → Row RowSchema')
    (e_builtin : Expr (Row RowSchema) (Row RowSchema'))
    (funcEq : ∀ row, f_udf row = runExpr e_builtin row)
    (pre : Pipeline PreInput (Database RowSchema))
    (post : Pipeline (Database RowSchema') PostOutput) (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.transform (Expr.udf udf_name f_udf))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.transform e_builtin)
        Pipeline.nil +++ post) input
```

Inputs (`f_udf`, `e_builtin`, `funcEq`) live at the **row level**; the conclusion lifts pointwise row equality to a Pipeline-level equation (via `DFOp_transform_equiv_of_funext` → `consOp_equiv_of_DFOp_equiv` → `HOE_rewrite_fragment`).

## How to concretize UDF

An UDF instance follows the **explicit three-component** template:

1. **`f_udf`** (`private def`) — the UDF function, a literal Lean translation of the Python lambda. Stays at the column level (`α → β`).
2. **`e_builtin`** (`private def`) — the declarative `Expr α β` term referencing engine-native operators.
3. **`funcEq`** (`private theorem`) — the column-level pointwise bridge `∀ y, f_udf y = y.bind (runExpr e_builtin)` (under D, `runExpr : Expr α β → α → Option β`).

Then a public `replace_*` corollary plumbs them through:

- **Row lift** of `f_udf`: `Row.transformAtColByName col_name f_udf` (in-place) or `Row.appendColByName col_name out_name f_udf` (column-add).
- **Row lift** of `e_builtin`: `Expr.updateColEByName col_name e_builtin` (in-place) or `Expr.addColEByName col_name out_name e_builtin` (column-add).
- **Row lift** of `funcEq`: `Row.transformAtColByName_eq_of_funcEq` (in-place) or `Row.appendColByName_eq_of_funcEq` (column-add).
- **Pipeline lift**: `UDF_rewrite_function` swallows the three row-level pieces.

Column access is **byName** throughout: the user supplies a `(col_name : ColName)` argument plus a `[FindCol RowSchema col_name <ColType>]` typeclass instance, and the underlying `ColumnRef` proof is synthesised automatically. Same pattern as `Expr.byName` / `Expr.avgOver` / etc.

No concrete UDF corollaries are currently checked in — only the framework theorem.
