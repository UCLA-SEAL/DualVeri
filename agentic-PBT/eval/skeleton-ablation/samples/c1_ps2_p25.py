class IntSignedZeroPadWidth8Format(SimplePairedExpr):
    col_types   = ["int"]
    is_bool     = False
    output_type = "string"

    def emit_udf_str(self, col: str) -> str:
        return f"F.udf(lambda x: format(x, '08d') if x is not None else None, StringType())({col})"

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.format_string('%08d', {col})"