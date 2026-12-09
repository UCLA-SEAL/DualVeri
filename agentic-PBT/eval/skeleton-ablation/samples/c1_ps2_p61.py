class IntArrayMin3NullSkipping(SimplePairedExpr):
    col_types = ["int", "int", "int"]
    is_bool = False
    output_type = ""

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return f"F.array_min(F.array({col_a}, {col_b}, {col_c}))"

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            "F.udf("
            "lambda x, y, z: None if all(v is None for v in (x, y, z)) "
            "else min(v for v in (x, y, z) if v is not None), "
            "IntegerType()"
            f")({col_a}, {col_b}, {col_c})"
        )