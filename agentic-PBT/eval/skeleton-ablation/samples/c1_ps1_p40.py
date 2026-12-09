class ExistsZeroVsSingletonIntersectSize(HOEPair):
    element_type = 'int'
    result_kind = 'bool'

    def emit_lhs(self):
        return f"F.coalesce(F.exists({ARR}, lambda _x: _x == F.lit(0)), F.lit(False))"

    def emit_rhs(self):
        return f"F.coalesce(F.size(F.array_intersect({ARR}, F.array(F.lit(0)))) > F.lit(0), F.lit(False))"