class StringLiteralAbaRegexpCount(SimplePairedExpr):
    col_types   = ["string"]
    is_bool     = False
    output_type = "int"

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.regexp_count({col}, F.lit('aba'))"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x.count('aba') if x is not None else None,"
            f" IntegerType())({col})"
        )