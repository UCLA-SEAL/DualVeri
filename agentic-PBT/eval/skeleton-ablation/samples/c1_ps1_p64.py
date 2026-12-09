class ExistsMirrorEqualZipWithReverseSwap(HOEPair):
    element_type = 'any'
    result_kind = 'bool'

    def emit_lhs(self):
        return f"F.exists(F.zip_with({ARR}, F.reverse({ARR}), lambda _x, _y: _x.eqNullSafe(_y)), lambda _z: _z)"

    def emit_rhs(self):
        return f"F.exists(F.zip_with(F.reverse({ARR}), {ARR}, lambda _x, _y: _x.eqNullSafe(_y)), lambda _z: _z)"