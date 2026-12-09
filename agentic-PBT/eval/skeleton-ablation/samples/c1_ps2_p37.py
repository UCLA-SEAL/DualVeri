class IntDistinctCount3ByArrayDistinct(SimplePairedExpr):
    col_types   = ["int", "int", "int"]
    is_bool     = False
    output_type = ""

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            f"F.udf(lambda x, y, z: len({{x, y, z}}), IntegerType())"
            f"({col_a}, {col_b}, {col_c})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return f"F.size(F.array_distinct(F.array({col_a}, {col_b}, {col_c})))"