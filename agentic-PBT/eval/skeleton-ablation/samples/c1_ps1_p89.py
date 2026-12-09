class CountNegativeZipWithRepeatIdentity(HOEPair):
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.filter(F.zip_with({ARR}, F.array_repeat(F.lit(0), F.size({ARR})), lambda _x, _z: _x), lambda _x: _x < F.lit(0)))"

    def emit_rhs(self):
        return f"F.size(F.filter({ARR}, lambda _x: _x < F.lit(0)))"