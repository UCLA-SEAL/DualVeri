class CountMirrorEqualZipWithReverseSwap(HOEPair):
    element_type = 'any'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.filter(F.zip_with({ARR}, F.reverse({ARR}), lambda _x, _y: _x.eqNullSafe(_y)), lambda _z: _z))"

    def emit_rhs(self):
        return f"F.size(F.filter(F.zip_with(F.reverse({ARR}), {ARR}, lambda _x, _y: _x.eqNullSafe(_y)), lambda _z: _z))"