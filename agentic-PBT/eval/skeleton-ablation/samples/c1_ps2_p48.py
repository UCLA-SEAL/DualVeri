class IntFirstSevenPosition3ByArrayPosition(SimplePairedExpr):
    col_types = ["int", "int", "int"]
    is_bool = False
    output_type = "int"

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            f"F.udf(lambda x, y, z: 1 if x == 7 else "
            f"(2 if y == 7 else (3 if z == 7 else 0)), "
            f"IntegerType())({col_a}, {col_b}, {col_c})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return f"F.array_position(F.array({col_a}, {col_b}, {col_c}), 7).cast('int')"