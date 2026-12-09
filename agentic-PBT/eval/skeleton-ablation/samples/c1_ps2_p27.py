class StringLPadZeroWidth7Truncate(SimplePairedExpr):
    col_types   = ["string"]
    is_bool     = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x.rjust(7, '0')[:7] if x is not None else None, "
            f"StringType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.lpad({col}, F.lit(7), F.lit('0'))"