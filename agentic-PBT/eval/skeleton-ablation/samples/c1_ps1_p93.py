class ExistsNegativeFlattenDoubleRepeatInvariant(HOEPair):
    element_type = 'double'
    result_kind = 'bool'

    def emit_lhs(self):
        return (
            f"F.coalesce("
            f"F.exists("
            f"F.flatten(F.transform({ARR}, lambda _x: F.array_repeat(_x, 2))), "
            f"lambda _x: _x.isNotNull() & (_x < F.lit(0))"
            f"), "
            f"F.lit(False)"
            f")"
        )

    def emit_rhs(self):
        return (
            f"F.coalesce("
            f"F.exists({ARR}, lambda _x: _x.isNotNull() & (_x < F.lit(0))), "
            f"F.lit(False)"
            f")"
        )"