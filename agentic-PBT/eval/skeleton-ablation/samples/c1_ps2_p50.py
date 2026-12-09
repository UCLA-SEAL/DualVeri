class StringLocateAAFromThirdPosition(SimplePairedExpr):
    col_types   = ["string"]
    is_bool     = False
    output_type = "int"

    def emit_pyspark_str(self, col: str) -> str:
        return f"F.locate('aa', {col}, 3)"

    def emit_udf_str(self, col: str) -> str:
        return (
            f"F.udf(lambda x: None if x is None else "
            f"(0 if x.find('aa', 2) < 0 else x.find('aa', 2) + 1), "
            f"IntegerType())({col})"
        )