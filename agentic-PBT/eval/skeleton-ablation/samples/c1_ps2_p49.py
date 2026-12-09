class IntArrayOverlap2NullAware(SimplePairedExpr):
    col_types = ["int", "int", "int", "int"]
    is_bool = True
    output_type = ""

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str, col_d: str) -> str:
        return f"F.arrays_overlap(F.array({col_a}, {col_b}), F.array({col_c}, {col_d}))"

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str, col_d: str) -> str:
        return (
            "F.udf("
            "lambda a, b, c, d: "
            "True if any(x is not None and y is not None and x == y "
            "for x in (a, b) for y in (c, d)) "
            "else (None if any(x is None for x in (a, b, c, d)) else False), "
            "BooleanType()"
            f")({col_a}, {col_b}, {col_c}, {col_d})"
        )