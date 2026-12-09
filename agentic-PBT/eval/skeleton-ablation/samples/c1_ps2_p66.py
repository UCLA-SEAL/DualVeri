class IntAnyEven3NullAwareExists(SimplePairedExpr):
    col_types   = ["int", "int", "int"]
    is_bool     = True
    output_type = ""

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            "F.udf("
            "lambda a, b, c: "
            "True if any(x is not None and x % 2 == 0 for x in (a, b, c)) "
            "else (None if any(x is None for x in (a, b, c)) else False), "
            "BooleanType()"
            f")({col_a}, {col_b}, {col_c})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            f"F.exists(F.array({col_a}, {col_b}, {col_c}), "
            f"lambda x: F.pmod(x, F.lit(2)) == F.lit(0))"
        )