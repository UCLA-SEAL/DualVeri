class StringOverlayFixedSlice(SimplePairedExpr):
    col_types = ["string"]
    is_bool = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x[:1] + 'XY' + x[4:] if x is not None else None, "
            f"StringType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.overlay({col}, F.lit('XY'), F.lit(2), F.lit(3))"