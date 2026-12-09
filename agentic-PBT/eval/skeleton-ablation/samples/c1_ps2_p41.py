class P41(SimplePairedExpr):
    col_types = ["bool", "bool"]
    is_bool = True
    output_type = ""

    def emit_pyspark_str(self, col_a: str, col_b: str) -> str:
        return (
            f"F.when({col_a}.isNull(), F.lit(None))"
            f".when({col_a}, {col_b})"
            f".otherwise(F.lit(True))"
        )

    def emit_udf_str(self, col_a: str, col_b: str) -> str:
        return (
            f"F.udf(lambda x, y: None if x is None else (y if x else True), "
            f"BooleanType())({col_a}, {col_b})"
        )