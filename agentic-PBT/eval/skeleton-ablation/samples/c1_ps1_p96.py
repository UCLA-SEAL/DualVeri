class ForallEvenReverseInvariant(HOEPair):
    element_type = 'int'
    result_kind = 'bool'

    def emit_lhs(self):
        return (
            f"F.coalesce("
            f"F.forall(F.reverse({ARR}), "
            f"lambda _x: _x.isNotNull() & ((_x % F.lit(2)) == F.lit(0))), "
            f"F.lit(True))"
        )

    def emit_rhs(self):
        return (
            f"F.coalesce("
            f"F.forall({ARR}, "
            f"lambda _x: _x.isNotNull() & ((_x % F.lit(2)) == F.lit(0))), "
            f"F.lit(True))"
        )