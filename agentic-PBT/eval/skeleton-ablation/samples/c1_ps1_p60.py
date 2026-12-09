class P60(HOEPair):
    element_type = 'any'
    result_kind = 'bool'

    def emit_lhs(self):
        _a = f"F.coalesce({ARR}, F.array())"
        return f"F.coalesce(F.array_min({_a}) == F.array_max({_a}), F.lit(True))"

    def emit_rhs(self):
        _a = f"F.coalesce({ARR}, F.array())"
        return f"(F.size(F.array_distinct(F.filter({_a}, lambda _x: _x.isNotNull()))) <= F.lit(1))"