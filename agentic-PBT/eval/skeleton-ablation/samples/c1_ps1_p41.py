class SizeParityPartitionVsNonNullFilter(HOEPair):
    """size(filter even non-null) + size(filter odd non-null) ≡ size(filter non-null)"""
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return (
            f"("
            f"F.size(F.filter({ARR}, lambda _x: _x.isNotNull() & ((_x % F.lit(2)) == F.lit(0)))) + "
            f"F.size(F.filter({ARR}, lambda _x: _x.isNotNull() & ((_x % F.lit(2)) != F.lit(0))))"
            f")"
        )

    def emit_rhs(self):
        return f"F.size(F.filter({ARR}, lambda _x: _x.isNotNull()))"