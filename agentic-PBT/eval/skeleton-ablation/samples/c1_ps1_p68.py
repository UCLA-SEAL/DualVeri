class ExistsEvenDistinctInvariant(HOEPair):
    element_type = 'int'
    result_kind = 'bool'

    def emit_lhs(self):
        return f"F.coalesce(F.exists(F.array_distinct({ARR}), lambda _x: _x.isNotNull() & (((_x % F.lit(2)) == F.lit(0)))), F.lit(False))"

    def emit_rhs(self):
        return f"F.coalesce(F.exists({ARR}, lambda _x: _x.isNotNull() & (((_x % F.lit(2)) == F.lit(0)))), F.lit(False))"