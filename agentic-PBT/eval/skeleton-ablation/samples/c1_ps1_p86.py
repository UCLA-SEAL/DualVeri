class SizeZipWithArrayRepeatSameLength(HOEPair):
    element_type = 'any'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.zip_with({ARR}, F.array_repeat(F.lit(0), F.size({ARR})), lambda _x, _y: _x))"

    def emit_rhs(self):
        return f"F.size({ARR})"