class IntNullIfEqualSqlThreeValued(SimplePairedExpr):
    col_types = ["int", "int"]
    is_bool = False
    output_type = ""

    def emit_udf_str(self, col_a: str, col_b: str) -> str:
        return (
            "F.udf(lambda x, y: None if (y is not None and x == y) else x, "
            f"IntegerType())({col_a}, {col_b})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str) -> str:
        return f"F.nullif({col_a}, {col_b})"