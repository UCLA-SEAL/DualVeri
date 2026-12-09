class StringSemicolonFieldCountBySplitSize(SimplePairedExpr):
    col_types   = ["string"]
    is_bool     = False
    output_type = "int"

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.size(F.split({col}, ';', -1))"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: x.count(';') + 1 if x is not None else None, "
            f"IntegerType())({col})"
        )