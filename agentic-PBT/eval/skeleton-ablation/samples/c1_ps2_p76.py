class IntAnyZero3ByArrayContains(SimplePairedExpr):
    col_types   = ["int", "int", "int"]
    is_bool     = True
    output_type = ""

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return f"F.array_contains(F.array({col_a}, {col_b}, {col_c}), 0)"

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            "F.udf("
            "lambda a, b, c: "
            "True if (a == 0 or b == 0 or c == 0) "
            "else (None if (a is None or b is None or c is None) else False), "
            "BooleanType()"
            f")({col_a}, {col_b}, {col_c})"
        )