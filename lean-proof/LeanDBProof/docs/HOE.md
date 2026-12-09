# HOE — Pipeline Fragment Replacement

## Running example: `existsE` rewrite over a `List Nat`

We'll ground the abstract HOE statement with a concrete running example: rewriting `Expr.existsE p` (built-in `arr.any p`) to the equivalent pipeline that runs `Expr.filterE p`, then `Expr.size`, then `Expr.gt 0` (filter the matches, take the length, check it's positive). Take:

```text
arr = [1, 2, 3, 4, 5],   p = (· > 3)
```

For this example, the two equivalent Exprs are:

- `e₁ = Expr.existsE p` — directly applies `arr.any p`.
- `e₂ = Expr.compose (Expr.filterE p) (Expr.compose Expr.size (Expr.gt 0))` — filter, take the size, then compare to 0.

Step by step:

1. **Apply `e₁`** (`Expr.existsE p`) to `arr`: `arr.any p = true` (4 and 5 satisfy `p`).

2. **Apply `e₂`** (the rewrite) to `arr`:

   - `Expr.filterE p` → `arr.filter p = [4, 5]`.
   - `Expr.size` → `[4, 5].length = 2`.
   - `Expr.gt 0` → `compare 2 0 == Ordering.gt` → `true`.

3. **Both reduce to `true`** → equivalent for this `arr` (and the List-level lemma below shows it for *every* `arr`).

## What HOE is

HOE's meta-theorem [`HOE_rewrite_fragment`](../LeanDBProof/PropertySkeleton/HOE.lean) says: if two Pipeline fragments `mid` and `midRewritten` are equivalent (`≋`), they can be substituted for one another inside any host context `pre +++ · +++ post`. The running example above is one concrete instance of an `Expr` equivalence; HOE lifts that equivalence into Pipeline contexts.

To state it formally, HOE takes the parameters listed below, each annotated with what it is in our running example.

**Schemas and types** (implicit — Lean infers them from the function arguments):

- **`PreInput`** — the value type the workflow consumes before producing the data that flows into `mid`.
- **`MidIn`** — the type flowing INTO `mid` (and out of `pre`).
- **`MidOut`** — the type flowing OUT of `mid` (and into `post`).
- **`PostOutput`** — the final type produced by `post`.

**Pipeline fragments and the equivalence proof**:

- **`mid`** and **`midRewritten`** — the two equivalent Pipeline fragments. In the running example, these wrap the array Expr `e₁` and `e₂` (e.g. as `Pipeline.consOp (DFOp.filter (Expr.compose (Expr.col colRef) e₁)) Pipeline.nil` for a Bool-result rewrite over an array column).
- **`midEquiv`** — the proof that `mid ≋ midRewritten`. This is what you build from the Expr-level equivalence (e.g., `Expr.existsE_eq_filter_size_gt_zero`).
- **`pre`** — the workflow producing the input to `mid`.
- **`post`** — the workflow consuming the output of `mid`.
- **`input`** — the value of type `PreInput` you actually run the whole pipeline on.

Putting all those parameters together, the full Lean signature is:

```lean
theorem HOE_rewrite_fragment
    -- (implicit type params omitted; see bullets above)
    (pre : Pipeline PreInput MidIn) (post : Pipeline MidOut PostOutput)
    (input : PreInput)
    (midEquiv : mid ≋ midRewritten) :
    -- LHS: run the whole pipeline with the original `mid`
    runPipeline (pre +++ mid +++ post) input
    -- RHS: same pipeline with `mid` swapped for `midRewritten`
      = runPipeline (pre +++ midRewritten +++ post) input
```

## What you need to concretize HOE

You provide one piece, then write a 1-line theorem that hands it to `HOE_rewrite_fragment`:

1. **Your Expr-level equivalence** — a List-level lemma plus the Expr-level lemma that lifts it. The Expr-level lemma asserts `e₁ ≃ e₂` (`Expr.equiv` — pointwise `runExpr` equality over every input).
2. **Pipeline-level `replace_*` theorem.** A thin wrapper that chains the standard 5-step lift (`HOE_rewrite_fragment → consOp_equiv_of_DFOp_equiv → DFOp_<filter/transform/...>_equiv_of_funext → intro row → exact <Expr-level lemma>`) — typically named `replace_<expr>_with_<rewrite>` (see the ExistsFilter instance below for the actual chain). The helpers `consOp_equiv_of_DFOp_equiv`, `DFOp_{filter,transform,groupBy,agg}_equiv_of_funext`, and `Row.transformAtCol_eq_of_funext` all live in [`Lemma/Pipeline.lean`](../LeanDBProof/Lemma/Pipeline.lean).

## Example: ExistsFilter ([`Corollary/HOE/ExistsFilter.lean`](../LeanDBProof/Corollary/HOE/ExistsFilter.lean))

This concretization rewrites `arr.any p` (existential) into `(arr.filter p).length > 0` (count-the-matches). The two array Exprs compute the same Bool for every `arr`; HOE then lifts that into any `DFOp.filter` context that uses such an Expr as its row predicate.

The HOE parameters specialise as:

| HOE piece | ExistsFilter instance |
|---|---|
| `e₁` (left side) | `Expr.existsE p` |
| `e₂` (right side) | `Expr.compose (Expr.filterE p) (Expr.compose Expr.size (Expr.gt 0))` |
| List-level fact | `List.any_eq_filter_length_pos` |
| Expr-level lemma | `Expr.existsE_eq_filter_size_gt_zero` |
| Pipeline-level theorem | `replace_existsE_with_filter_size_gt_zero` |

Each piece in detail:

**List-level lemma** (the algebraic content):

```lean
theorem List.any_eq_filter_length_pos {Elem : Type}
    (p : Elem → Bool) (l : List Elem) :
    -- For every list, "exists a satisfying element" equals
    -- "filtered list is non-empty".
    l.any p = decide (0 < (l.filter p).length) := by
  -- Proven by induction on the list (one case for each constructor).
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x with
    | true  => simp [List.any, List.filter, hp]
    | false => simp [List.any, List.filter, hp, ih]
```

**Expr-level lemma**. Bridges the List lemma and `Expr.gt 0`'s `Ord.compare`-based decision form:

```lean
theorem Expr.existsE_eq_filter_size_gt_zero {Elem : Type}
    (p : Elem → Bool) (l : List Elem) :
    runExpr (Expr.existsE p) l
      = runExpr (Expr.compose (Expr.filterE p)
                   (Expr.compose Expr.size (Expr.gt 0))) l
```

*Proof sketch* (full Lean proof in [`Corollary/HOE/ExistsFilter.lean`](../LeanDBProof/Corollary/HOE/ExistsFilter.lean)):

1. Unfold `runExpr` on both sides and rewrite the left side using `List.any_eq_filter_length_pos`.
2. Both sides now talk about `(l.filter p).length`, but the right side uses `Ord.compare` (from `Expr.gt 0`) while the left side uses `decide (0 < n)`. Generalise the length to `n : Nat`.
3. Case-split on `n`: both forms reduce to the same `Bool`.

**Pipeline-level theorem** (`replace_existsE_with_filter_size_gt_zero`). For Bool-result Exprs (like `existsE`), the array Expr is wrapped inside `DFOp.filter (Expr.compose (Expr.col colRef) ·)` — the column-extracting compose lets the array predicate act on a row's `List Elem` column:

```lean
theorem replace_existsE_with_filter_size_gt_zero
    {PreInput PostOutput : Type} {RowSchema : Schema}
    {colName : ColName} {Elem : Type}
    (colRef : ColumnRef RowSchema colName (List Elem))
    (p : Elem → Bool) ... :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter
          (Expr.compose (Expr.col colRef) (Expr.existsE p)))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.filter (Expr.compose (Expr.col colRef)
          (Expr.compose (Expr.filterE p)
            (Expr.compose Expr.size (Expr.gt 0)))))
        Pipeline.nil +++ post) input := by
  -- Standard 5-step lift chain.
  apply HOE_rewrite_fragment              -- peel off pre/post host context
  apply consOp_equiv_of_DFOp_equiv        -- reduce Pipeline ≋ to DFOp ≈
  apply DFOp_filter_equiv_of_funext       -- reduce DFOp ≈ to Expr pointwise
  intro row
  -- The remaining goal is the Expr-level lemma applied to the column value.
  exact Expr.existsE_eq_filter_size_gt_zero p (Row.getCol colRef row)
```

For List-result rewrites (e.g. `filterE+filterE`, `transformE+transformE`), the array Expr can't sit directly inside `DFOp.filter`. Instead it's applied to a `List Elem` column via `Row.transformAtCol colRef ...` wrapped in `Expr.udf "..."` inside `DFOp.transform`. See [`Corollary/HOE/FilterFilter.lean`](../LeanDBProof/Corollary/HOE/FilterFilter.lean).
