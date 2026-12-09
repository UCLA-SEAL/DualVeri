class CountNullsViaNegativeComparisonTransformVsFilter(HOEPair):
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.filter(F.transform({ARR}, lambda _x: _x < F.lit(0)), lambda _z: _z.isNull()))"

    def emit_rhs(self):
        return f"F.size(F.filter({ARR}, lambda _x: _x.isNull()))"