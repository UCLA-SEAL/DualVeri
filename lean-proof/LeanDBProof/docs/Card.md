# Card — Operator-Parameterized Cardinality Relations

## Running example: filter cardinality on a 3-row Database

We'll ground the abstract Card statement with a concrete running example: bounding the output row count of `DFOp.filter` on a 3-row database with columns `(country, city, age)`:

```text
db = [("Korea", "Seoul", 30, ()),
      ("Korea", "Busan", 25, ()),
      ("USA",   "NYC",   35, ())]                  -- |db| = 3
e : Expr (Row RowSchema) Bool = "age > 28"         -- true on Seoul (30)
                                                   -- and NYC (35),
                                                   -- false on Busan (25)
```

For this example, the op, the cardinality reader, and the cardinality relation are:

- `op = .consOp (DFOp.filter e) .nil` — the one-step suffix that keeps every input row for which `e` is `true`.
- `outCard = (DataKind.flat RowSchema).size` — output cardinality is the output's row count.
- `rel = fun inputCard outputCard => outputCard ≤ inputCard` — output cardinality is bounded by input cardinality.

Step by step:

1. **Apply `op`** to `db`:

   ```text
   runPipeline (.consOp (DFOp.filter e) .nil) db
     = runDFOp (DFOp.filter e) db
     = [("Korea", "Seoul", 30, ()),
        ("USA",   "NYC",   35, ())]
   ```

2. **Measure both cardinalities**: `(DataKind.flat RowSchema).size db = 3`, `outCard <output> = 2`.

3. **Check `rel`** between input and output cardinality: `rel 3 2` is `2 ≤ 3` ✓.

The algebraic content here is `List.length_filter_le` (filtering can only drop rows). Card lifts this op-local fact into any host pipeline: no matter what `pre` workflow produces `db`, the bound still holds at the end.

## What Card is

Card's meta-theorem [`Card_relation_lift`](../LeanDBProof/PropertySkeleton/Raw/Card.lean) (bundled form: [`CardSpec.replace`](../LeanDBProof/PropertySkeleton/Bundle/Card.lean)) says: if a per-operator cardinality relation `rel` holds between every input's row count and the cardinality read off the op's output, the same relation holds when the op is appended to any upstream pipeline `pre`. This is the paper's `CardRel(|D|, |execute(D, op)|)` form: `rel : Nat → Nat → Prop` sees only the two cardinalities, and `outCard` plays the role of the `|·|` on the output side. The running example above is one concrete cardinality relation; Card lifts it compositionally.

To state it formally, Card takes the parameters listed below, each annotated with what it is in our running example.

**Schemas and types** (implicit — Lean infers them from the function arguments):

- **`PreInput`** — the value type the workflow consumes before producing `op`'s input data.
- **`InputKind`** — a `DataKind` tag (defined in [`Basic.lean`](../LeanDBProof/Basic.lean)) for the shape of data flowing INTO `op`. Two cases:
  - `.flat RowSchema` — a flat `Database RowSchema = List (Row RowSchema)`.
  - `.grouped KeySchema RowSchema` — a `GroupedDatabase KeySchema RowSchema` (a `List (Row KeySchema × List (Row RowSchema))` produced by `groupBy`).

  `DataKind.toType` recovers the runtime type. In our example: `.flat RowSchema`.
- **`Out`** — the type flowing OUT of `op`. Unconstrained, because `outCard` below carries the cardinality reading. In our example: `Database RowSchema` (filter preserves the flat shape).

**The op, the cardinality reader, the relation, and the proof obligation** (these are what you actually pass to `Card_relation_lift`):

- **`op : Pipeline InputKind.toType Out`** — the workload suffix whose cardinality you want to characterise. A single DFOp is `.consOp dfOp .nil`, a single Action is `.consAction action .nil`; multi-step suffixes come for free. In our example: `.consOp (DFOp.filter e) .nil`.
- **`outCard : Out → Nat`** — how to read a cardinality off `op`'s output: `OutputKind.size` for a DFOp suffix, `List.length` for a data-returning Action (`take`/`collect`), `id` for `Action.count` (whose output already is the cardinality). In our example: `(DataKind.flat RowSchema).size`.
- **`rel : Nat → Nat → Prop`** — the relation between input cardinality and output cardinality. It sees only the two row counts; relations that depend on the input *contents* rather than its row count alone (e.g. an `explode`-style sum of array lengths) are outside Card's scope. In our example: `fun inputCard outputCard => outputCard ≤ inputCard`.
- **`cardinalityInvariant : ∀ d, rel (InputKind.size d) (outCard (runPipeline op d))`** — the op-local proof: for every input `d`, the relation holds between the input and output cardinalities. The "algebraic content" of the property.
- **`pre`** — the workflow producing `op`'s input data.
- **`input`** — the value of type `PreInput` you actually run the whole pipeline on.

`DataKind.size` (used in the bullets above and in the signature below) recovers `List.length` uniformly across both flat and grouped databases — both are lists at runtime, so cardinality is well-defined for either kind (for a grouped database it counts the groups):

```lean
def DataKind.size : (kind : DataKind) → kind.toType → Nat
  | .flat _,      db  => db.length
  | .grouped _ _, gdb => gdb.length
```

Putting all those parameters together, the full Lean signature is:

```lean
theorem Card_relation_lift
    -- (implicit type/kind params omitted; see bullets above)
    (op : Pipeline InputKind.toType Out)
    (outCard : Out → Nat)
    (rel : Nat → Nat → Prop)
    (cardinalityInvariant : ∀ d : InputKind.toType,
       rel (InputKind.size d) (outCard (runPipeline op d)))
    (pre : Pipeline PreInput InputKind.toType) (input : PreInput) :
    rel
      -- Input side: the cardinality of the data produced by `pre`.
      (InputKind.size (runPipeline pre input))
      -- Output side: the cardinality of the data after appending `op`.
      (outCard (runPipeline (pre +++ op) input))
```

## What you need to concretize Card

You provide three pieces, then write a 1-line theorem that hands them to `Card_relation_lift`:

1. **The cardinality reader `outCard`** — how to turn `op`'s output into a `Nat` (`OutputKind.size`, `List.length`, or `id`; see the bullet above).
2. **The relation `rel`** — a `Prop`-valued relation between input cardinality and output cardinality (two `Nat`s).
3. **The op-local cardinality invariant `cardinalityInvariant`** — proof that for every input `d`, `rel (InputKind.size d) (outCard (runPipeline op d))` holds. The algebraic content; usually a one-liner from a `List.length_*` lemma.
4. **Pipeline-level `replace_*` theorem** — a 1-line wrapper that hands the pieces to `Card_relation_lift`. Typically named `replace_<op>_cardinality` (see the Filter instance below for the actual invocation).

## Example: Filter cardinality ([`Corollary/Raw/Card/Filter.lean`](../LeanDBProof/Corollary/Raw/Card/Filter.lean))

This concretization asserts that **`DFOp.filter` cannot increase row count**: every output row is one of the input rows. The op-local fact is `List.length_filter_le`; Card lifts it into any pipeline that ends with a filter step.

The Card parameters specialise as:

| Card piece | Filter cardinality instance |
|---|---|
| `op` | `.consOp (DFOp.filter e) .nil` |
| `outCard` | `(DataKind.flat RowSchema).size` |
| `rel` | `fun inputCard outputCard => outputCard ≤ inputCard` |
| `cardinalityInvariant` | `Card_filter_inv` |
| Pipeline-level theorem | `replace_filter_cardinality` |

Each piece in detail:

**Op** (`op = .consOp (DFOp.filter e) .nil`) — the standard filter operator parameterised by a Bool-valued row predicate `e : Expr (Row RowSchema) Bool`, as a one-step suffix.

**Cardinality reader** (`outCard = (DataKind.flat RowSchema).size`) — the output is a flat database; its cardinality is the row count.

**Relation** (`rel = fun inputCard outputCard => outputCard ≤ inputCard`) — output cardinality is bounded above by input cardinality.

**Op-local cardinality invariant** (`cardinalityInvariant = Card_filter_inv`):

```lean
theorem Card_filter_inv {RowSchema : Schema}
    (e : Expr (Row RowSchema) Bool) :
    -- For every database, the filtered output's length is ≤ the input length.
    ∀ db : Database RowSchema,
      (DataKind.flat RowSchema).size
          (runPipeline (.consOp (DFOp.filter e) .nil) db)
        ≤ (DataKind.flat RowSchema).size db := by
  intro db
  -- Unfold `runPipeline`, `DataKind.size`, and `runDFOp` to expose
  -- `List.length` on the filtered database; then apply the standard
  -- library lemma.
  change (db.filter (fun row => (runExpr e row).getD false)).length
           ≤ db.length
  exact List.length_filter_le _ db
```

**Pipeline-level theorem** (`replace_filter_cardinality`). A 1-line invocation that hands the pieces to `Card_relation_lift`:

```lean
theorem replace_filter_cardinality
    {PreInput : Type} {RowSchema : Schema} (e : Expr (Row RowSchema) Bool)
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    -- Output cardinality after appending the filter is ≤ input cardinality.
    (DataKind.flat RowSchema).size
        (runPipeline (pre +++ Pipeline.consOp
                        (DFOp.filter e) Pipeline.nil) input)
      ≤ (DataKind.flat RowSchema).size (runPipeline pre input) :=
  Card_relation_lift (.consOp (DFOp.filter e) .nil)
    ((DataKind.flat RowSchema).size)
    (fun inputCard outputCard => outputCard ≤ inputCard)
    (Card_filter_inv e) pre input
```

## Action suffixes

Because `op` is a `Pipeline`, Action-terminated workloads are covered by the same theorem — no separate Action variant is needed:

| Action | `op` | `outCard` | Cardinality law |
|---|---|---|---|
| `take n` | `.consAction (.take n) .nil` | `List.length` | `\|take n D\| = min n \|D\|` |
| `collect` | `.consAction .collect .nil` | `List.length` | `\|collect D\| = \|D\|` |
| `count` | `.consAction .count .nil` | `id` | `count D = \|D\|` |

`Action.first` and `Action.isEmpty` have no cardinality-valued output (an `Option (Row _)` and a `Bool` respectively), so they are not Card instances.
