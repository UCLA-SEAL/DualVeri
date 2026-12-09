class IntPositiveCount3ByArrayFilter(SimplePairedExpr):
    col_types   = ["int", "int", "int"]
    is_bool     = False
    output_type = "int"

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            "F.udf("
            "lambda x, y, z: sum(1 for v in (x, y, z) if v is not None and v > 0), "
            "IntegerType()"
            f")({col_a}, {col_b}, {col_c})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            f"F.size(F.filter(F.array({col_a}, {col_b}, {col_c}), "
            f"lambda x: x > 0))"
        )