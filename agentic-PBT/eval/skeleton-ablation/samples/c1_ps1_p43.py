class P43(HOEPair):
    element_type = 'any'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.coalesce({ARR}, F.array()))"

    def emit_rhs(self):
        return f"F.aggregate(F.coalesce({ARR}, F.array()), F.lit(0), lambda _acc, _x: _acc + F.lit(1))"