class P75(HOEPair):
    element_type = 'int'
    result_kind = 'bool'

    def emit_lhs(self):
        return (
            f"F.coalesce("
            f"F.exists({ARR}, lambda _x: (_x % F.lit(2)) == F.lit(0)), "
            f"F.lit(False))"
        )

    def emit_rhs(self):
        return (
            f"F.coalesce("
            f"F.array_contains("
            f"F.transform({ARR}, lambda _x: (_x % F.lit(2)) == F.lit(0)), "
            f"F.lit(True)), "
            f"F.lit(False))"
        )