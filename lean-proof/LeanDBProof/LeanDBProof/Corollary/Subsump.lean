-- Subsump corollary samples (Operator-Parameterized Bag
-- Relations). `Fillna` realises the catalog entry `op = fillna`,
-- `bag_rel = bag_eq_per_row_map` (round_014) in both presentations:
-- Raw states the op-local invariant (`Subsump_fillna_inv`) plus the
-- pipeline-level lift (`replace_fillna_bag`); Bundle packages the same
-- pieces as a `SubsumpSpec` (`fillnaBagEqPerRowMap`) whose `.replace`
-- yields the corollary.
import LeanDBProof.Corollary.Raw.Subsump.Fillna
import LeanDBProof.Corollary.Bundle.Subsump.Fillna
