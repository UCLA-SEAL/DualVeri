class StringUtf8HexUpper(SimplePairedExpr):
    col_types = ["string"]
    is_bool = False
    output_type = ""

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.hex(F.encode({col}, 'UTF-8'))"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x.encode('utf-8').hex().upper() "
            f"if x is not None else None, StringType())({col})"
        )