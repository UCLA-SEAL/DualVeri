class P85(HOEPair):
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.array_except(F.filter({ARR}, lambda _x: _x < F.lit(0)), {ARR}))"

    def emit_rhs(self):
        return "F.lit(0)"