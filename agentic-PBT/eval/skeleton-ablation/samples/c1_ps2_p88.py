class IntNonZeroOrNullCount3ByArrayRemove(SimplePairedExpr):
    col_types   = ["int", "int", "int"]
    is_bool     = False
    output_type = "int"

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            f"F.udf(lambda x, y, z: len([v for v in (x, y, z) if v != 0]), "
            f"IntegerType())({col_a}, {col_b}, {col_c})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return f"F.size(F.array_remove(F.array({col_a}, {col_b}, {col_c}), 0))"