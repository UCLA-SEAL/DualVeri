class CountNullFilterVsSizeMinusNonNullFilter(HOEPair):
    element_type = 'any'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.filter({ARR}, lambda _x: _x.isNull()))"

    def emit_rhs(self):
        return f"F.size({ARR}) - F.size(F.filter({ARR}, lambda _x: _x.isNotNull()))"