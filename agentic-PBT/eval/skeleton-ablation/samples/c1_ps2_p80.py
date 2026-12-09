class IntUnsignedRightShiftOneByTwosComplement(SimplePairedExpr):
    col_types   = ["int"]
    is_bool     = False
    output_type = "int"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: ((x % (1 << 64)) >> 1) if x is not None else None, "
            f"LongType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.shiftrightunsigned({col}.cast('bigint'), 1)"