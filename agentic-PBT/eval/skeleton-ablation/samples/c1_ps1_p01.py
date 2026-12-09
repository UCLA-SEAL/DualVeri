class SizeReverse(HOEPair):
    """size(reverse(arr)) ≡ size(arr)"""
    element_type = 'any'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.reverse({ARR}))"

    def emit_rhs(self):
        return f"F.size({ARR})"