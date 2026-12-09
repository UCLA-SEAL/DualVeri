-- UDF corollary samples. Both the Raw (loose-arg) and Bundle
-- presentations are demonstrated on representative entries so the two
-- styles can be compared side-by-side: `IntBitwiseNot` for the
-- single-column shape, `IntBitwiseAndTwoCols` for the binary
-- (two-column, product-carrier) shape, and `IntLeastThreeCols` for
-- the ternary (three-column) strict shape. `IntNvl2SelectStringArms`
-- and `StringEltTwoChoicesDynamicIndex` are null-branching entries
-- modelled directly (not via the strict `UdfPair*` skeleton), enabled
-- by the nullable `Expr.udf`.
import LeanDBProof.Corollary.Raw.UDF.IntBitwiseNot
import LeanDBProof.Corollary.Bundle.UDF.IntBitwiseNot
import LeanDBProof.Corollary.Raw.UDF.IntBitwiseAndTwoCols
import LeanDBProof.Corollary.Bundle.UDF.IntBitwiseAndTwoCols
import LeanDBProof.Corollary.Raw.UDF.IntLeastThreeCols
import LeanDBProof.Corollary.Bundle.UDF.IntLeastThreeCols
import LeanDBProof.Corollary.Raw.UDF.IntNvl2SelectStringArms
import LeanDBProof.Corollary.Raw.UDF.StringEltTwoChoicesDynamicIndex
