class IntAtLeastTwoNonNulls3(SimplePairedExpr):
    col_types = ["int", "int", "int"]
    is_bool = True

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return f"F.atleast_n_non_nulls(2, {col_a}, {col_b}, {col_c})"

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            "F.udf("
            "lambda x, y, z: ((x is not None) + (y is not None) + (z is not None)) >= 2, "
            "BooleanType()"
            f")({col_a}, {col_b}, {col_c})"
        )