class P72(HOEPair):
    element_type = 'int'
    result_kind = 'bool'

    def emit_lhs(self):
        return (
            f"F.coalesce("
            f"F.forall({ARR}, lambda _x: ((_x % F.lit(2)) == F.lit(0))), "
            f"F.lit(True)"
            f")"
        )

    def emit_rhs(self):
        return (
            f"F.coalesce("
            f"F.aggregate("
            f"{ARR}, "
            f"F.lit(True), "
            f"lambda _acc, _x: (_acc & F.coalesce(((_x % F.lit(2)) == F.lit(0)), F.lit(True)))"
            f"), "
            f"F.lit(True)"
            f")"
        )