class CountSelfZipEqualityVsNonNullFilter(HOEPair):
    element_type = 'any'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.filter(F.zip_with({ARR}, {ARR}, lambda _x, _y: _x == _y), lambda _z: _z))"

    def emit_rhs(self):
        return f"F.size(F.filter({ARR}, lambda _x: _x.isNotNull()))"