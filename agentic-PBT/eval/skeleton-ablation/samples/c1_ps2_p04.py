class IntLowByteBitCount(SimplePairedExpr):
    """(x % 256).bit_count() ≡ F.bit_count(F.pmod(col, 256))"""
    col_types   = ["int"]
    is_bool     = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: (x % 256).bit_count() if x is not None else None, "
            f"IntegerType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.bit_count(F.pmod({col}, F.lit(256)))"