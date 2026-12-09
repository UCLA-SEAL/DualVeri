class ForallNonPositiveNullsAllowedVsArrayMax(HOEPair):
    element_type = 'int'
    result_kind = 'bool'

    def emit_lhs(self):
        return f"F.coalesce(F.forall({ARR}, lambda _x: _x.isNull() | (_x <= F.lit(0))), F.lit(True))"

    def emit_rhs(self):
        return f"(F.coalesce(F.array_max({ARR}), F.lit(0)) <= F.lit(0))"