class StringAsciiEncodeReplaceRoundTrip(SimplePairedExpr):
    col_types   = ["string"]
    is_bool     = False
    output_type = ""

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x.encode('ascii', 'replace').decode('ascii') "
            f"if x is not None else None, StringType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.decode(F.encode({col}, 'US-ASCII'), 'US-ASCII')"