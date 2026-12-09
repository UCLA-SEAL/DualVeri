class P58(HOEPair):
    element_type = 'any'
    result_kind = 'bool'

    def emit_lhs(self):
        return f"F.exists({ARR}, lambda _x: _x.isNull())"

    def emit_rhs(self):
        return f"F.size(F.array_except({ARR}, F.filter({ARR}, lambda _x: _x.isNotNull()))) > F.lit(0)"