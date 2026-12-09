class DoubleNanvlNullOnReplacementNaN(SimplePairedExpr):
    col_types   = ["double", "double"]
    is_bool     = False
    output_type = ""

    def emit_udf_str(self, col_a: str, col_b: str) -> str:
        return (
            "F.udf("
            "lambda x, y: (None if y != y or y is None else y) if x != x else x, "
            "DoubleType()"
            f")({col_a}, {col_b})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str) -> str:
        return f"F.nanvl({col_a}, F.when(F.isnan({col_b}), None).otherwise({col_b}))"