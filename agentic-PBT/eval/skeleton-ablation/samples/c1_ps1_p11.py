class SizeArrayRemoveZeroVsFilter(HOEPair):
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.array_remove({ARR}, F.lit(0)))"

    def emit_rhs(self):
        return f"F.size(F.filter({ARR}, lambda _x: _x.isNull() | (_x != F.lit(0))))"