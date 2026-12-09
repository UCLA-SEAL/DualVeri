class IntLongBinTwosComplement(SimplePairedExpr):
    col_types   = ["int"]
    is_bool     = False
    output_type = "string"

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.bin({col})"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: bin(x)[2:] if x is not None and x >= 0 "
            f"else (bin(x + (1 << 64))[2:] if x is not None else None), "
            f"StringType())({col})"
        )