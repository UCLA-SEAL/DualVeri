class StringUtf8OctetLength(SimplePairedExpr):
    """len(x.encode('utf-8'))  ≡  F.octet_length(col)"""
    col_types   = ["string"]
    is_bool     = False
    output_type = "int"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: len(x.encode('utf-8')) if x is not None else None, "
            f"IntegerType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.octet_length({col})"