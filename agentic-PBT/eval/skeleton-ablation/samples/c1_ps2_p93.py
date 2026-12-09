class StringArrayRepeatJoinNullElement(SimplePairedExpr):
    col_types   = ["string", "int"]
    is_bool     = False
    output_type = ""

    def emit_udf_str(self, col_a: str, col_b: str) -> str:
        return (
            "F.udf("
            "lambda s, x: None if x is None else "
            "'|'.join((['<NULL>' if s is None else s] * (x % 5))), "
            "StringType()"
            f")({col_a}, {col_b})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str) -> str:
        return (
            f"F.array_join("
            f"F.array_repeat({col_a}, F.pmod({col_b}, F.lit(5))), "
            f"'|', "
            f"'<NULL>'"
            f")"
        )