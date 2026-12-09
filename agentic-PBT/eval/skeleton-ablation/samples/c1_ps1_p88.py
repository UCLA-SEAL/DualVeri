class ExistsNullVsArrayContainsIsNullTransform(HOEPair):
    element_type = 'any'
    result_kind = 'bool'

    def emit_lhs(self):
        return f"F.exists({ARR}, lambda _x: _x.isNull())"

    def emit_rhs(self):
        return f"F.array_contains(F.transform({ARR}, lambda _x: _x.isNull()), F.lit(True))"