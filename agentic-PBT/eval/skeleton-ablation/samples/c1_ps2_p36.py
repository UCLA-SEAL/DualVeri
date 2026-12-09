class IntLow5BitsModulo32ByBitMask(SimplePairedExpr):
    col_types   = ["int"]
    is_bool     = False
    output_type = "int"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x % 32 if x is not None else None, "
            f"IntegerType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"{col}.bitwiseAND(F.lit(31))"