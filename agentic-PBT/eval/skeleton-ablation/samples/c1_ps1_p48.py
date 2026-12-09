class NullCountFilterSortInvariant(HOEPair):
    """size(filter(array_sort(arr), x -> x is null)) ≡ size(filter(arr, x -> x is null))"""
    element_type = 'any'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.filter(F.array_sort({ARR}), lambda _x: _x.isNull()))"

    def emit_rhs(self):
        return f"F.size(F.filter({ARR}, lambda _x: _x.isNull()))"