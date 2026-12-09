class IntBoundedTryDivideNullOnZero(SimplePairedExpr):
    col_types   = ["int", "int"]
    is_bool     = False
    output_type = "double"

    def emit_pyspark_str(self, col_a: str, col_b: str) -> str:
        return (
            f"F.try_divide("
            f"F.pmod({col_a}, F.lit(1000000)), "
            f"F.pmod({col_b}, F.lit(1000))"
            f")"
        )

    def emit_udf_str(self, col_a: str, col_b: str) -> str:
        return (
            f"F.udf(lambda x, y: None if x is None or y is None or (y % 1000) == 0 "
            f"else float(x % 1000000) / float(y % 1000), DoubleType())"
            f"({col_a}, {col_b})"
        )