class StringRepeatPmod6ByPythonMultiply(SimplePairedExpr):
    col_types = ["string", "int"]
    is_bool = False
    output_type = ""

    def emit_udf_str(self, col_a: str, col_b: str) -> str:
        return (
            f"F.udf(lambda x, y: x * (y % 6) if x is not None and y is not None else None, "
            f"StringType())({col_a}, {col_b})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str) -> str:
        return f"F.repeat({col_a}, F.pmod({col_b}, F.lit(6)))"