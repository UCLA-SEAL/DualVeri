class ExistsZeroOrOneVsArrayIntersectSize(HOEPair):
    element_type = 'int'
    result_kind = 'bool'

    def emit_lhs(self):
        return f"F.coalesce(F.exists({ARR}, lambda _x: _x.isNotNull() & ((_x == F.lit(0)) | (_x == F.lit(1)))), F.lit(False))"

    def emit_rhs(self):
        return f"F.coalesce(F.size(F.array_intersect({ARR}, F.array(F.lit(0), F.lit(1)))) > F.lit(0), F.lit(False))"