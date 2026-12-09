# Decomp — Aggregation Decomposition

## Running example: count rows grouped by country

We'll ground the abstract Decomp statement with a concrete running example: count rows grouped by country, on a 3-row database with columns `(country, city, age)`:

```text
[("Korea", "Seoul", 30, ()),
 ("Korea", "Busan", 25, ()),
 ("USA",   "NYC",   35, ())]
```

For this example, the triple is:

- `aggregator = countAgg` — counts rows in its input database, returns a one-column row `(count, ())`.
- `recombine = countRecombine` — sums the `cnt` column across all per-group rows.
- `rel = Eq` — exact equality of the two results.

Step by step:

1. **Apply `aggregator` globally** to the 3-row db: `runExpr aggregator db = (3, ())`.

2. **Group by country** (using `key = Expr.byName "country"`):

   ```text
   [⟨("Korea", ()), [("Korea","Seoul",30,()), ("Korea","Busan",25,())]⟩,
    ⟨("USA",   ()), [("USA","NYC",  35, ())]⟩]
   ```

3. **Apply `aggregator` per group**, tagging with the key:

   - Korea group → `(2, ())`
   - USA group → `(1, ())`

   ```text
   [⟨("Korea", ()), (2, ())⟩,
    ⟨("USA",   ()), (1, ())⟩]
   ```

4. **Apply `recombine`** to the tagged list: `countRecombine` sums the `cnt` columns → `(3, ())`.

5. **Check `rel`** between step 1 and step 4: `Eq` requires `(3, ()) = (3, ())`. ✓

## What Decomp is

Decomp's meta-theorem [`Decomp_aggregation_lift`](../LeanDBProof/PropertySkeleton/Decomp.lean) says: if you have a triple `(aggregator, recombine, rel)` such that "apply `aggregator` to the whole database" is `rel`-related to "group the database, apply `aggregator` per group, then recombine", that relationship holds inside any workflow that produces such a database. The running example above is one concrete instance; Decomp generalizes the step-1-vs-step-4 equivalence to any database, any aggregator, any schemas.

To state it formally, Decomp takes the parameters listed below, each annotated with what it is in our running example.

**Schemas and types** (implicit — Lean infers them from the function arguments):

- **`PreInput`** — type of the value the workflow consumes before producing the database. In our example the workflow consumes no meaningful input, so `PreInput = Unit` and you'd pass `()`.
- **`RowSchema`** — the columns of the input database. In our example: `[⟨"country", String⟩, ⟨"city", String⟩, ⟨"age", Nat⟩]`. Each row carries one value per column.
- **`KeySchema`** — the columns of the grouping key (typically a subset of `RowSchema`'s columns). In our example: `[⟨"country", String⟩]`. A key row looks like `("Korea", ())`.
- **`AggSchema`** — each group is collapsed into a single "aggregate row" by `aggregator`. This is that aggregate row's schema. For count: `[⟨"cnt", Nat⟩]` — each group becomes a one-column row holding its count.
- **`RecombineSchema`** — the final row's schema after `recombine` merges the per-group aggregate rows. May differ from `AggSchema`. For count: `[⟨"cnt", Nat⟩]` (same). For avg, would be `[⟨"min", Nat⟩, ⟨"max", Nat⟩]`.

**Functions, the relation, and the proof obligation** (these are what you actually pass to `Decomp_aggregation_lift`):

- **`aggregator`** — the per-group aggregator: takes a (sub-)database, produces one `AggSchema` row. In our example: `countAgg` — counts the rows in its input.
- **`recombine`** — takes the list of per-group tagged rows (each is a key row prepended to an aggregate row, hence schema `KeySchema ⊕ AggSchema`) and merges them into one `RecombineSchema` row. In our example: sums the per-group `cnt` columns.
- **`rel`** — the relation we want between the global `aggregator` result and the recombined result. For count: `Eq`. For avg: a min/max bound.
- **`key`** — extracts the grouping key from a row. In our example: `Expr.byName "country"`.
- **`decompositionLaw`** — the proof you must supply: for every database, applying `aggregator` globally is `rel`-related to grouping + per-group `aggregator` + recombining. For count, this is `count_decomp`: global count = sum of per-group counts.
- **`pre`** — the workflow that produces the input database when you run it on a value of type `PreInput`.
- **`input`** — the value of type `PreInput` you run `pre` on (i.e. `runPipeline pre input` produces the database). If `PreInput = Unit`, the only possible value is `()`.

Putting all of these together, the full Lean signature is:

```lean
theorem Decomp_aggregation_lift
    -- (implicit type/schema params and `[DecidableEq (Row KeySchema)]` omitted;
    -- see bullets above)
    (aggregator : Expr (Database RowSchema) (Row AggSchema))
    (recombine : Database (KeySchema ⊕ AggSchema) → Row RecombineSchema)
    (rel : Row AggSchema → Row RecombineSchema → Prop)
    (key : Expr (Row RowSchema) (Row KeySchema))
    (decompositionLaw : ∀ db : Database RowSchema,
       rel (runExpr aggregator db)               -- LHS: aggregator on whole db
           (recombine                            -- RHS: recombine of
             ((db.groupBy (runExpr key)).map     --   per-group results,
                (fun pair =>                     --   each tagged with key
                  Row.append _ _ pair.key
                    (runExpr aggregator pair.subDB)))))
    (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    rel
      -- LHS: run pre to get a db, then apply aggregator globally.
      (runExpr aggregator (runPipeline pre input))
      -- RHS: extend pre with groupBy + agg, run the whole pipeline,
      -- then recombine the per-group results.
      (recombine (runPipeline
        (pre +++ .consOp (.groupBy key)
                          (.consOp (.agg aggregator) .nil)) input))
```

## What you need to concretize Decomp

You provide four pieces. The first three you design; the fourth is a 1-line wrapper that combines them into a concrete corollary.

**1. Output schemas: `AggSchema` and `RecombineSchema`.**

- `AggSchema` — the shape of the row that `aggregator` produces *for each group*. E.g. for count, `[⟨"cnt", Nat⟩]` (one column holding the count).
- `RecombineSchema` — the shape of the row that `recombine` produces *after merging all per-group results*. May equal `AggSchema` (count: same `[⟨"cnt", Nat⟩]`) or differ (avg's `(min, max)` interval is `[⟨"min", Nat⟩, ⟨"max", Nat⟩]`).

**2. The triple `(aggregator, recombine, rel)`.**

- **`aggregator`** — type `Expr (Database RowSchema) (Row AggSchema)`.
  - **Purpose**: collapse a database's rows into a single aggregate value (wrapped as a Row).
  - **Input**: a database (the whole input db in the global step, or one group's rows in the per-group step).
  - **Output**: a single `Row AggSchema`.
  - **Form**: an Expr (so it can be embedded inside the Pipeline as the per-group aggregation operator).
  - **Count example**: `countAgg` (counts the rows of its input).
- **`recombine`** — type `Database (KeySchema ⊕ AggSchema) → Row RecombineSchema`.
  - **Purpose**: merge the per-group aggregate results (each tagged with its key) into a single final result.
  - **Input**: the per-group results — each row is the group's key prepended to its aggregator output.
  - **Output**: one `Row RecombineSchema`.
  - **Form**: a plain function (not an Expr; applied externally, after `runPipeline`).
  - **Count example**: `countRecombine` (sums the per-group `cnt` columns).
- **`rel`** — type `Row AggSchema → Row RecombineSchema → Prop`.
  - **Purpose**: assert what relationship must hold between the global aggregator result and the recombined per-group result. `decompositionLaw` (next item) is the proof that it does.
  - **Input**: a `Row AggSchema` (the global aggregator result) and a `Row RecombineSchema` (the recombined per-group result).
  - **Output**: a `Prop`.
  - **Count example**: `Eq` (exact equality). For avg: a min/max bound.

**3. `decompositionLaw`** — the proof that for *every* input database `db`, `rel` holds between the left side (apply `aggregator` globally to `db`) and the right side (groupBy, apply `aggregator` per group, then recombine). Schematically (each `pair` below is one per-group entry with fields `pair.key` and `pair.subDB`):

```text
∀ db, rel (runExpr aggregator db)
          (recombine ((db.groupBy key).map
                       (fun pair => (pair.key,
                                     runExpr aggregator pair.subDB))))
```

**This is the hard part**, typically using helper lemmas in [`Lemma/GroupBy.lean`](../LeanDBProof/Lemma/GroupBy.lean) and [`Lemma/ListUtil.lean`](../LeanDBProof/Lemma/ListUtil.lean) (see the count example below for the usage pattern).

**4. Pipeline-level `replace_*` theorem.** A thin wrapper that hands items 1–3 to `Decomp_aggregation_lift`. The result is a concrete corollary downstream code calls to apply Decomp to your specific aggregation — typically named `replace_<your_aggregation>_with_groupby_<your_aggregation>` (see the count instance below for the actual invocation).

## Example: count instance ([`Corollary/Decomp/Count.lean`](../LeanDBProof/Corollary/Decomp/Count.lean))

Count is the simplest Decomp concretization: it asserts that the **global row count of a database equals the sum of per-group row counts**. Both the per-group aggregate result and the recombined result are a one-column `(cnt : Nat)` row, so `RecombineSchema = AggSchema`. The relation is exact equality (`Eq`).

The Decomp parameters specialise as:

| Decomp parameter | Count instance |
|---|---|
| `AggSchema` | `[⟨"cnt", Nat⟩]` |
| `RecombineSchema` | `[⟨"cnt", Nat⟩]` (same as `AggSchema`) |
| `aggregator` | `countAgg` (counts rows in its input) |
| `recombine` | `countRecombine` (sums per-group `cnt` columns) |
| `rel` | `Eq` |

Each piece in detail:

**Schema.** A one-column schema holding the count value:

```lean
abbrev CountSchema : Schema := [⟨"cnt", Nat⟩]
```

**Aggregator** (`aggregator = countAgg`):

```lean
def countAgg {RowSchema : Schema} :
    Expr (Database RowSchema) (Row CountSchema) :=
  -- Compose two stages: count the rows of the input database (gives a Nat),
  -- then wrap that Nat as a one-column `Row CountSchema`.
  Expr.compose Expr.count (Expr.udf "wrap_count" (fun n => (n, ())))
```

**Recombine** (`recombine = countRecombine`):

```lean
def countRecombine {KeySchema : Schema} :
    Database (KeySchema ⊕ CountSchema) → Row CountSchema :=
  fun perGroupResults =>
    let cntRef : ColumnRef (KeySchema ⊕ CountSchema) "cnt" Nat :=
      ColumnRef.appendRight KeySchema .head
    -- Extract each per-group result's `cnt` Nat; sum them; wrap back as
    -- a one-column `Row CountSchema`.
    ((perGroupResults.map (Row.getCol cntRef)).sum, ())
```

**Relation** (`rel = Eq`) — exact equality of two `Row CountSchema` values.

**Decomposition law** (`decompositionLaw = count_decomp`). The theorem statement is:

```lean
theorem count_decomp {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema) :
    -- Applying `countAgg` to the whole `db` equals recombining the
    -- per-group `countAgg` results (one row per group, tagged with the
    -- group's key).
    runExpr countAgg db = countRecombine
      ((db.groupBy key).map
        (fun pair =>
          Row.append _ _ pair.key (runExpr countAgg pair.subDB)))
```

*Proof sketch* (full Lean proof in [`Corollary/Decomp/Count.lean`](../LeanDBProof/Corollary/Decomp/Count.lean)):

1. Unfold the definitions on both sides — both reduce to `(some Nat, ())`.
2. Compare the `Nat` parts. The goal becomes "global row count equals sum of per-group row counts".
3. That's exactly `Database.groupBy_sum_length` (from `Lemma/GroupBy.lean`).

(`Lemma/GroupBy.lean` also provides `Database.groupBy_sum_f` — sum of per-group `Σf` equals global `Σf` — which anticipates a future `sum` aggregation instance.)

**Pipeline-level theorem** (`replace_count_with_groupby_count`). A 1-line invocation that hands the four pieces (`countAgg`, `countRecombine`, `Eq`, `key`) plus the proven `count_decomp` to `Decomp_aggregation_lift`:

```lean
theorem replace_count_with_groupby_count ... :=
  Decomp_aggregation_lift countAgg countRecombine Eq key
    (count_decomp (runExpr key)) pre input
```