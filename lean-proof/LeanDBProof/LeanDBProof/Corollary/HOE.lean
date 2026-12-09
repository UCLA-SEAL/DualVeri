-- HOE corollary samples (Higher-Order Expression Equivalence
-- Rewrite, catalog under `proof_pipeline/candidate_generation/hoe/catalog`).
-- Re-activated: `SizeReverse` demonstrates both presentations
-- on the catalog's simplest in-scope pair — both sides builtin `Expr`s
-- over the nullable-int array column plus the column-level `funcEq`.
-- Raw states one Pipeline-level corollary per applicable op via the
-- `DFOp_<op>_equiv_of_funext` → `consOp_equiv_of_DFOp_equiv` →
-- `HOE_rewrite_fragment` chain (the HOE skeleton ships no per-op
-- one-liner helpers); Bundle packages the same six fragments as
-- `HoeInstance` values whose `.replace` yields each corollary (one
-- instance per op — `HoeInstance` bundles Pipeline fragments, so
-- unlike `UdfPair` there is no single per-pair bundle).
import LeanDBProof.Corollary.Raw.HOE.SizeReverse
import LeanDBProof.Corollary.Bundle.HOE.SizeReverse
