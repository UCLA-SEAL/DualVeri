class SizeZeroNullAwarePartitionVsSize(HOEPair):
    """size(filter(arr, x→x=0 or x is null)) + size(filter(arr, x→x is not null and x!=0)) ≡ size(arr)"""
    min_version = "3.1"
    element_type = "int"
    result_kind = "int"

    def emit_lhs(self):
        lhs = (
            f"F.size(F.filter({ARR}, lambda _x: ((_x == F.lit(0)) | _x.isNull()))) + "
            f"F.size(F.filter({ARR}, lambda _x: (_x.isNotNull() & (_x != F.lit(0)))))"
        )
        return f"F.when({ARR}.isNull(), F.size({ARR})).otherwise({lhs})"

    def emit_rhs(self):
        return f"F.size({ARR})"