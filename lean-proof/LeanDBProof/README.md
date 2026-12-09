# LeanDBProof

Lean 4 formalization of the recurring property families evaluated in the paper (see [`../README.md`](../README.md) for how everything maps to it). It provides machine-checked Lean proofs of each family's meta-theorem — **HOE, UDF, Decomp, Card, Subsump** — and their concrete instances. `lake build` is the single source of truth; the development is `sorry`-free.

For per-family details and extension recipes, see [`docs/`](docs/README.md).

> Family names are used throughout. The **AggDecomp** family keeps its established `Decomp` namespace inside Lean, and **Card** is formalized here as part of the library but is not part of the paper's four-family evaluation.

## Repository structure

```text
LeanDBProof/
├── Basic.lean             DB model: Schema, Row, Database, KeyedRows,
│                          DataKind, DFOp, Action, Pipeline, Expr.
│                          `Database.groupBy` defined as
│                          `(db.map key).dedup.map (fun k => ⟨k,
│                          db.filter (· = k)⟩)` so that downstream
│                          properties inherit Mathlib's List
│                          machinery (mem_filter, mem_dedup, Perm).
├── Lemma.lean             umbrella
├── Lemma/                 helpers split by topic (not by MP):
│   ├── Pipeline.lean      Pipeline / DFOp / Row semantic-equivalence
│   │                      helpers (runPipeline_append, DFOp.equiv_of_eq,
│   │                      consOp_equiv_of_DFOp_equiv,
│   │                      DFOp_*_equiv_of_funext family,
│   │                      Row.transformAtCol_eq_of_funext,
│   │                      Row.getCol_appendRight) plus UDF column→row
│   │                      lifts (Row.transformAtColByName_eq_of_funcEq,
│   │                      Row.appendColByName_eq_of_funcEq).
│   ├── ListUtil.lean      Pure List / Nat / Rat utilities (foldl_min /
│   │                      foldl_max, sum_map helpers, countP / flatten
│   │                      / Option Bool, dedup permutation, eraseDups,
│   │                      sorted-desc + Rat.floor for percentile,
│   │                      fold1 + op-pull for bitwise aggregators).
│   └── GroupBy.lean       Database.groupBy lemmas: core structural
│                          (groupBy_perm, groupBy_sum_length / _sum_f /
│                          _prod_f / _all_f / _any_f), partition facts
│                          (_subDB_subset / _super / _eq_filter),
│                          filterMap variants for skip-null aggregators,
│                          pooled bounds for avg / covar, eraseDups /
│                          fold1 / skipNull envelope helpers.
├── PropertySkeleton.lean  umbrella
├── PropertySkeleton/      Meta-theorems, up to three presentations per family:
│   ├── Raw/               Loose-argument theorems, one file per family
│   │                      (HOE pipeline-fragment replacement; UDF row-level
│   │                      UDF↔builtin rewrite; Decomp aggregation
│   │                      decomposition; Card cardinality relations;
│   │                      Subsump bag relations).
│   ├── Bundle/            Structure-packaged form of each family.
│   └── Typeclass/         Typeclass form (Decomp).
├── Corollary.lean         umbrella
└── Corollary/             concrete per-family instances, mirroring the
    │                      skeleton presentations:
    ├── Raw/               Loose-argument instances, one dir per family.
    ├── Bundle/            Bundled-form instances.
    └── Typeclass/         Typeclass-form instances (Decomp).
```

## Formalized instances

### HOE (Higher-Order Expression Equivalence Rewrite)

Each instance has both the Expr-level rewrite (`Expr.X_eq_Y`) and the Pipeline-level lift (`replace_X_with_Y`) via the standard chain `HOE_rewrite_fragment ∘ consOp_equiv_of_DFOp_equiv ∘ DFOp_*_equiv_of_funext`. Bool-result rewrites (#1, #2, #5, #6) lift inside `DFOp.filter`; List-result rewrites (#3, #4) lift inside `DFOp.transform` via `Row.transformAtCol` over a `List α` column. Rule #4 (`transformE+transformE`) Pipeline lift is restricted to the same-type case (`α → α → α`) since `Row.transformAtCol` preserves the column schema.

| # | Original (`e₁`) | Alternative (`e₂`) | Status | File |
| --- | --- | --- | --- | --- |
| 1 | `exists(arr, f)` | `size(filter(arr, f)) > 0` | ✓ | `Corollary/HOE/ExistsFilter.lean` |
| 2 | `forall(arr, f)` | `size(filter(arr, λx. ¬f x)) = 0` | ✓ | `Corollary/HOE/ForallFilter.lean` |
| 3 | `filter(filter(arr, f), g)` | `filter(arr, λx. f x ∧ g x)` | ✓ | `Corollary/HOE/FilterFilter.lean` |
| 4 | `transform(transform(arr, u), v)` | `transform(arr, λx. v(u x))` | ✓ | `Corollary/HOE/TransformTransform.lean` |
| 5 | `exists(transform(arr, u), p)` | `exists(arr, λx. p(u x))` | ✓ | `Corollary/HOE/TransformExists.lean` |
| 6 | `array_contains(arr, c)` | `exists(arr, λx. x = c)` | ✓ | `Corollary/HOE/ArrayContains.lean` |

### UDF (UDF Counterpart Equivalence Rewrite)

LHS uses `Expr.udf` (opaque) and RHS uses a declarative builtin Expr (`Expr.substringSql`, `Expr.strLength`, `Expr.arrayAppend`, `Expr.arrayMaxLong`) wrapped via `Expr.updateColEByName` (in-place, same-type) or `Expr.addColEByName` (column-add, type-changing). Under D's universal Option lift, builtins have non-Opt type signatures; null propagation is handled by `runExpr`'s outer `Option`. `UDF_rewrite_op_pair` formalises `f_udf ≡ f_builtin ⟹ op(f_udf) ≡ op(f_builtin)` row-level neutrally; the column-level pointwise `funcEq` is lifted to row level by `Row.transformAtColByName_eq_of_funcEq` / `Row.appendColByName_eq_of_funcEq` in `Lemma/Pipeline.lean`.

| # | UDF (`f_udf`) | Builtin (`f_builtin`) | Axis | Status | File |
| --- | --- | --- | --- | --- | --- |
| 1 | `λs. s[lo:hi] if s ≠ None else None` | `substring(s, lo+1, hi-lo)` | in-place | ✓ | `Corollary/UDF/PythonSlice.lean` |
| 2 | `λarr. arr ++ [c] if arr ≠ None else None` | `array_append(arr, c)` | in-place | ✓ | `Corollary/UDF/ArrayAppend.lean` |
| 3 | `λs. len(s) if s ≠ None else None` | `length(s)` | column-add (`Option String → Option Nat`) | ✓ | `Corollary/UDF/Length.lean` |
| 4 | `λarr. max(arr) if arr ≠ None ∧ arr ≠ [] else None` | `array_max(arr)` | column-add (`Option (List Nat) → Option Nat`) | ✓ | `Corollary/UDF/ArrayMaxLong.lean` |

### Decomp (Aggregation Decomposition)

| # | Aggregation (`f`) | Recombine (`Recombine_f`) | Expected Relation (`AggRel_f`) | Status | File |
| --- | --- | --- | --- | --- | --- |
| 1 | `count` | `Σ Lᵢ` | `G = Σ Lᵢ` (exact) | ✓ | `Corollary/Decomp/Count.lean` |
| 2 | `avg` | `(min Lᵢ, max Lᵢ)` | `min Lᵢ ≤ G ≤ max Lᵢ` | ✓ | `Corollary/Decomp/Avg.lean` |
| 3 | `cutoff(X, p)` | `min Lᵢ` | `G ≥ min Lᵢ` | ✓ (instantiated at `p = 1/\|X\|`, i.e. cutoff = max) | `Corollary/Decomp/Cutoff.lean` |

### Card (Operator-Parameterized Cardinality Relations)

For each `op`, an input/output cardinality relation `CardRel_op(D, |execute(D, op)|)` lifts compositionally inside any pipeline. `Card_relation_lift` is the meta-theorem; `DataKind.size` recovers `.length` uniformly across `.flat` / `.grouped`.

| # | Operator | Cardinality relation | Status | File |
| --- | --- | --- | --- | --- |
| 1 | `filter(pred)` | `\|O\| ≤ \|I\|` | ✓ | `Corollary/Card/Filter.lean` |
| 2 | `transform(f)` | `\|O\| = \|I\|` | ✓ | `Corollary/Card/Transform.lean` |

### Subsump (Operator-Parameterized Bag Relations)

For each `op`, an element-level bag relation `BagRel_op(D, execute(D, op))` lifts compositionally inside any pipeline. `Subsump_bag` is the meta-theorem.

| # | Operator | Bag relation | Status | File |
| --- | --- | --- | --- | --- |
| 1 | `filter(pred)` | `∀ x ∈ I, pred(x) = T → x ∈ O` | ✓ | `Corollary/Subsump/Filter.lean` |
| 2 | `transform(f)` | `∀ x ∈ I, f(x) ∈ O` | ✓ | `Corollary/Subsump/Transform.lean` |

## Building

```sh
lake build
```
