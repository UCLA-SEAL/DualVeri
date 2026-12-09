class StringUtf8Base64(SimplePairedExpr):
    col_types   = ["string"]
    is_bool     = False
    output_type = ""

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.base64(F.encode({col}, 'UTF-8'))"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: __import__('base64').b64encode(x.encode('utf-8')).decode('ascii') "
            f"if x is not None else None, StringType())({col})"
        )