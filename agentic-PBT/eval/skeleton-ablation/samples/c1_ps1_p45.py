class ArrayPositionAfterRemoveZeroIsZero(HOEPair):
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.coalesce(F.array_position(F.array_remove({ARR}, 0), 0), F.lit(0)).cast('long')"

    def emit_rhs(self):
        return "F.lit(0).cast('long')"