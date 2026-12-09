# Per-Family Documentation

Detailed explanations and extension recipes for each formalised meta-property. See [`../README.md`](../README.md) for the `LeanDBProof/` tour and [`../../README.md`](../../README.md) for how everything maps to the paper.

Each family corresponds to one of the paper's property families. Layered architecture:
`Basic.lean` → `Lemma/*` → `PropertySkeleton/{Raw,Bundle,Typeclass}/<Family>.lean` → `Corollary/{Raw,Bundle,Typeclass}/<Family>/*.lean`.

Each meta-theorem is stated in up to three parallel presentations (**Raw** loose-argument theorem, **Bundle** structure-packaged, **Typeclass**); all prove the same result.

| Family | Doc | Meta-theorem (Lean) | Corollary instances |
| --- | --- | --- | --- |
| HOE | [HOE](HOE.md) | `PropertySkeleton/Raw/HOE.lean` | `Corollary/Raw/HOE/` |
| UDF | [UDF](UDF.md) | `PropertySkeleton/Raw/UDF.lean` | `Corollary/Raw/UDF/` |
| Decomp | [Decomp](Decomp.md) | `PropertySkeleton/Raw/Decomp.lean` | `Corollary/Raw/Decomp/` |
| Card | [Card](Card.md) | `PropertySkeleton/Raw/Card.lean` | `Corollary/Raw/Card/` |
| Subsump | [Subsump](Subsump.md) | `PropertySkeleton/Raw/Subsump.lean` | `Corollary/Raw/Subsump/` |

Each per-family doc covers: what the meta-theorem says, the running example (where applicable), what you need to concretize a new instance, and a worked example walkthrough.

## Cross-cutting

- **New `Expr` constructor vs `Expr.udf`**: add a constructor when the engine should "see through" the operation (e.g. a new HOE array op, or a new UDF builtin-side primitive). Use `Expr.udf` for opaque per-row functions.
- **Helper placement** (by topic, not by family): pipeline / DFOp / Row equivalence helpers (`runPipeline_append`, `DFOp_*_equiv_of_funext`, `Row.transformAtCol_eq_of_funext`) live in `Lemma/Pipeline.lean`; pure List / Nat / Rat utilities in `Lemma/ListUtil.lean`; `Database.groupBy` lemmas in `Lemma/GroupBy.lean`.
- **Build verification**: `lake build` from repo root. The codebase is `sorry`-free.
