# Subsump — Operator-Parameterized Bag Relations

## Running example: fillna bag relation on a 3-row Database

We'll ground the abstract Subsump statement with a concrete running example: tracking the bag (multiset) of rows through `DFOp.fillna` on a 3-row database with columns `(city, age)`, where one `city` cell is null:

```text
db = [(some "Seoul", 30, ()),
      (none,         25, ()),      -- null city
      (some "NYC",   35, ())]
op = DFOp.fillna "city" "Unknown"  -- null city cells become "Unknown"
```

`fillna` is a pure per-row cell transform. Writing `f` for the row map it applies (`fillnaRowMap "city" "Unknown"`: null `city` → `"Unknown"`, other cells untouched), the op, the bag relation, and the output are:

- `op = .consOp (DFOp.fillna "city" "Unknown") .nil` — the one-step suffix.
- `rel = fun d out => out.Perm (d.map f)` — the output is a multiset-permutation of the per-row-mapped input (`bag_eq_per_row_map`).

Step by step:

1. **Apply `op`** to `db`:

   ```text
   runPipeline (.consOp (DFOp.fillna "city" "Unknown") .nil) db
     = runDFOp (DFOp.fillna "city" "Unknown") db
     = db.map f
     = [(some "Seoul",   30, ()),
        (some "Unknown", 25, ()),
        (some "NYC",     35, ())]
   ```

2. **Check `rel`** between input and output: the output is literally `db.map f`, so `(db.map f).Perm (db.map f)` holds by reflexivity.

Where Card only constrains *how many* output rows there are, Subsump constrains *which elements* end up in the output — here, that `fillna` neither reorders, drops, nor duplicates rows; it only maps each row through `f`. That is an element-level fact, not a size-level one.

## What Subsump is

Subsump's meta-theorem [`Subsump_bag`](../LeanDBProof/PropertySkeleton/Raw/Subsump.lean) (bundled form: [`SubsumpSpec.replace`](../LeanDBProof/PropertySkeleton/Bundle/Subsump.lean)) says: if a per-operator bag relation `rel d (runPipeline op d)` holds for every input `d`, the same relation holds when the op is appended to any upstream pipeline `pre`. The running example above is one concrete bag relation; Subsump lifts it compositionally.

To state it formally, Subsump takes the parameters listed below, each annotated with what it is in our running example.

**Schemas and types** (implicit — Lean infers them from the function arguments):

- **`PreInput`** — the value type the workflow consumes before producing `op`'s input data.
- **`InputKind`** — a `DataKind` tag (defined in [`Basic.lean`](../LeanDBProof/Basic.lean)) for the shape of data flowing INTO `op`. Two cases:
  - `.flat RowSchema` — a flat `Database RowSchema = List (Row RowSchema)`.
  - `.grouped KeySchema RowSchema` — a `GroupedDatabase KeySchema RowSchema` (a `List (Row KeySchema × List (Row RowSchema))` produced by `groupBy`).

  `DataKind.toType` recovers the runtime type. In our example: `.flat RowSchema`.
- **`Out`** — the type flowing OUT of `op`. Unconstrained: the bag relation talks about the output value directly, so no cardinality reader is needed. In our example: `Database RowSchema` (fillna preserves the flat shape).

**The op, the relation, and the proof obligation** (these are what you actually pass to `Subsump_bag`):

- **`op : Pipeline InputKind.toType Out`** — the workload suffix whose element-level behaviour you want to characterise. A single DFOp is `.consOp dfOp .nil`, a single Action is `.consAction action .nil`; multi-step suffixes come for free. In our example: `.consOp (DFOp.fillna "city" "Unknown") .nil`.
- **`rel : InputKind.toType → Out → Prop`** — the relation between input data and output data. Element-level (talks about which elements are present), unlike Card's size-level relation; note there is no `outCard` reader, because the output value itself is the relation's argument. In our example: `fun d out => out.Perm (d.map f)`.
- **`bagInvariant : ∀ d, rel d (runPipeline op d)`** — the op-local proof: for every input `d`, the relation holds between `d` and the output of running `op` on `d`. The "algebraic content" of the property.
- **`pre`** — the workflow producing `op`'s input data.
- **`input`** — the value of type `PreInput` you actually run the whole pipeline on.

Putting all those parameters together, the full Lean signature is:

```lean
theorem Subsump_bag
    -- (implicit type/kind params omitted; see bullets above)
    (op : Pipeline InputKind.toType Out)
    (rel : InputKind.toType → Out → Prop)
    (bagInvariant : ∀ d : InputKind.toType, rel d (runPipeline op d))
    (pre : Pipeline PreInput InputKind.toType) (input : PreInput) :
    rel
      -- Input side: the data produced by `pre`.
      (runPipeline pre input)
      -- Output side: the data after appending `op`.
      (runPipeline (pre +++ op) input)
```

Same shape as Card (`Card_relation_lift`), but `rel` takes the output *value* (`Out`) directly instead of a cardinality `Nat`, so Subsump needs no `outCard` reader — element-level rather than size-level.

## What you need to concretize Subsump

You provide two pieces, then write a 1-line theorem that hands them to `Subsump_bag`:

1. **The relation `rel`** — a `Prop`-valued relation between input data and output data, expressed at the element level.
2. **The op-local bag invariant `bagInvariant`** — proof that for every input `d`, `rel d (runPipeline op d)` holds. The algebraic content; usually a one-liner from a `List.mem_*` / `List.Perm` lemma.
3. **Pipeline-level `replace_*` theorem** — a 1-line wrapper that hands the two pieces to `Subsump_bag`. Typically named `replace_<op>_bag` (see the Fillna instance below for the actual invocation).

## Example: Fillna bag relation ([`Corollary/Raw/Subsump/Fillna.lean`](../LeanDBProof/Corollary/Raw/Subsump/Fillna.lean))

This concretization asserts that **`DFOp.fillna` preserves the row bag up to a per-row map**: the output is a multiset-permutation of `db.map f`. Because fillna's output is *literally* `db.map f`, the op-local fact is just `List.Perm.refl`; Subsump lifts it into any pipeline that ends with a fillna step.

The Subsump parameters specialise as:

| Subsump piece | Fillna bag instance |
|---|---|
| `op` | `.consOp (DFOp.fillna name fillValue) .nil` |
| `rel` | `fun d out => out.Perm (d.map (fillnaRowMap name fillValue))` |
| `bagInvariant` | `Subsump_fillna_inv` |
| Pipeline-level theorem | `replace_fillna_bag` |

Each piece in detail:

**Op** (`op = .consOp (DFOp.fillna name fillValue) .nil`) — the standard fillna operator, as a one-step suffix; `name` is the target column and `fillValue : α` the replacement for its null cells.

**Row map** (`fillnaRowMap name fillValue`) — the per-row cell transform fillna applies, matching the `runDFOp` clause definitionally:

```lean
def fillnaRowMap {RowSchema : Schema} (name : ColName) {α : Type}
    [finder : FindCol RowSchema name α] (fillValue : α) :
    Row RowSchema → Row RowSchema :=
  Row.transformAtCol finder.proof (fun cell => some (cell.getD fillValue))
```

**Relation** (`rel = fun d out => out.Perm (d.map (fillnaRowMap name fillValue))`) — the output is a multiset-permutation of the per-row-mapped input (`bag_eq_per_row_map`).

**Op-local bag invariant** (`bagInvariant = Subsump_fillna_inv`):

```lean
theorem Subsump_fillna_inv {RowSchema : Schema} (name : ColName) {α : Type}
    [finder : FindCol RowSchema name α] (fillValue : α) :
    ∀ db : Database RowSchema,
      (runPipeline (.consOp (DFOp.fillna name fillValue) .nil) db).Perm
        (db.map (fillnaRowMap name fillValue)) := by
  intro db
  -- `runPipeline (.consOp (DFOp.fillna …) .nil) db` reduces to
  -- `runDFOp (DFOp.fillna …) db = db.map (fillnaRowMap …)`.
  change (db.map (fillnaRowMap name fillValue)).Perm
           (db.map (fillnaRowMap name fillValue))
  exact List.Perm.refl _
```

**Pipeline-level theorem** (`replace_fillna_bag`). A 1-line invocation that hands the two pieces (the relation and the op-local invariant) to `Subsump_bag`:

```lean
theorem replace_fillna_bag
    {PreInput : Type} {RowSchema : Schema} (name : ColName) {α : Type}
    [finder : FindCol RowSchema name α] (fillValue : α)
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    (runPipeline (pre +++ Pipeline.consOp
        (DFOp.fillna name fillValue) Pipeline.nil) input).Perm
      ((runPipeline pre input).map (fillnaRowMap name fillValue)) :=
  Subsump_bag (.consOp (DFOp.fillna name fillValue) .nil)
    (fun d out => out.Perm (d.map (fillnaRowMap name fillValue)))
    (Subsump_fillna_inv name fillValue) pre input
```

The same shape extends to `DFOp.replace` (round_016), the other `bag_eq_per_row_map` pair: its row map is `Option.map (fun v => if v = toReplace then newValue else v)` instead, and the invariant is again `List.Perm.refl`.
