class ForallNonNegativeVsArrayMin(HOEPair):
    element_type = 'int'
    result_kind = 'bool'

    def emit_lhs(self):
        return (
            f"F.coalesce("
            f"F.forall(F.filter({ARR}, lambda _x: _x.isNotNull()), "
            f"lambda _x: _x >= F.lit(0)), "
            f"F.lit(True))"
        )

    def emit_rhs(self):
        return f"(F.coalesce(F.array_min({ARR}), F.lit(0)) >= F.lit(0))"