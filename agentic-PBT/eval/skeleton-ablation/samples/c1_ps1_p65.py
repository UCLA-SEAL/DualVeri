class CountPositiveFilterVsIndicatorTransformFilter(HOEPair):
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.filter({ARR}, lambda _x: _x.isNotNull() & (_x > F.lit(0))))"

    def emit_rhs(self):
        return f\"F.size(F.filter(F.transform({ARR}, lambda _x: F.when(_x.isNotNull() & (_x > F.lit(0)), F.lit(1)).otherwise(F.lit(0))), lambda _x: _x == F.lit(1)))\"