class StringSqlQuoteBackslashApostrophe(SimplePairedExpr):
    col_types = ["string"]
    is_bool = False
    output_type = ""

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.quote({col})"

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf(lambda x: \"'\" + x.replace('\\\\', '\\\\\\\\').replace(\"'\", \"\\\\'\") + \"'\" "
            f"if x is not None else None, StringType())({col})"
        )