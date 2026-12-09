class IntPrintableAsciiChrByPmod(SimplePairedExpr):
    col_types   = ["int"]
    is_bool     = False
    output_type = "string"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: chr((x % 95) + 32) if x is not None else None, "
            f"StringType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.chr(F.pmod({col}, F.lit(95)) + F.lit(32))"