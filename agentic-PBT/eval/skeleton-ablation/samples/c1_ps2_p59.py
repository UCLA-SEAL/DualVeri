class IntThousandsGroupedFormatNumber(SimplePairedExpr):
    col_types   = ["int"]
    is_bool     = False
    output_type = "string"

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.format_number({col}, 0)"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: format(x, ',d') if x is not None else None, "
            f"StringType())({col})"
        )