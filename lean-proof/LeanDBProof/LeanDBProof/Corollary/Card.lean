-- Card corollary samples (Operator-Parameterized Cardinality
-- Relations). `Filter` realises the catalog entry `op = filter`,
-- `card_rel = card_le_input` (round_004 `FilterCardinalityRel`) in
-- both presentations: Raw states the op-local invariant
-- (`Card_filter_inv`) plus the pipeline-level lift
-- (`replace_filter_cardinality`); Bundle packages the same pieces as
-- a `CardSpec` (`filterCardLeInput`) whose `.replace` yields the
-- corollary.
import LeanDBProof.Corollary.Raw.Card.Filter
import LeanDBProof.Corollary.Bundle.Card.Filter
