class CountEvenFilterReverseInvariant(HOEPair):
    """size(filter(reverse(arr), x -> x is not null and x % 2 = 0)) ≡ size(filter(arr, x -> x is not null and x % 2 = 0))"""
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.filter(F.reverse({ARR}), lambda _x: _x.isNotNull() & ((_x % F.lit(2)) == F.lit(0))))"

    def emit_rhs(self):
        return f"F.size(F.filter({ARR}, lambda _x: _x.isNotNull() & ((_x % F.lit(2)) == F.lit(0))))"