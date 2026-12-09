class IntPmod65536HexByConv(SimplePairedExpr):
    col_types   = ["int"]
    is_bool     = False
    output_type = "string"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: format(x % 65536, 'x') if x is not None else None, "
            f"StringType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.lower(F.conv(F.pmod({col}, F.lit(65536)), 10, 16))"