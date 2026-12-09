class ArrayPositionZeroVsPredicateTransformPosition(HOEPair):
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.array_position({ARR}, 0)"

    def emit_rhs(self):
        return f"F.array_position(F.transform({ARR}, lambda _x: _x == F.lit(0)), True)"