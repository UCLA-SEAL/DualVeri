class StringFirstUtf8ByteByAscii(SimplePairedExpr):
    col_types   = ["string"]
    is_bool     = False
    output_type = "int"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: None if x is None else "
            f"(0 if x == '' else x.encode('utf-8')[0]), IntegerType())({col})"
        )

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.ascii({col})"