class StringUrlEncodeUtf8Form(SimplePairedExpr):
    col_types   = ["string"]
    is_bool     = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            "F.udf("
            "lambda x: __import__('urllib.parse', fromlist=['quote_plus']).quote_plus("
            "x, safe='*-._'"
            ").replace('~', '%7E') if x is not None else None, "
            "StringType()"
            f")({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.url_encode({col})"