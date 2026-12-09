class SizeZipWithEmptyRightVsSize(HOEPair):
    """size(zip_with(arr, cast(array() as array<int>), (x, _) -> x)) ≡ size(arr)"""
    min_version = "3.1"
    element_type = 'any'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.zip_with({ARR}, F.array().cast('array<int>'), lambda _x, _y: _x))"

    def emit_rhs(self):
        return f"F.size({ARR})"