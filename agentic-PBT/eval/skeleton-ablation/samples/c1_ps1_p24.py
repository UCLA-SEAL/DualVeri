class ForallNonNegativeDistinctInvariant(HOEPair):
    element_type = 'int'
    result_kind = 'bool'

    def emit_lhs(self):
        return f"F.coalesce(F.forall(F.array_distinct({ARR}), lambda _x: _x >= F.lit(0)), F.lit(True))"

    def emit_rhs(self):
        return f"F.coalesce(F.forall({ARR}, lambda _x: _x >= F.lit(0)), F.lit(True))"