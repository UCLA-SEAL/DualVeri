class IntGreatestNullSkipping(SimplePairedExpr):
    """Null-skipping integer maximum: explicit UDF logic ≡ F.greatest."""
    col_types   = ["int", "int"]
    is_bool     = False
    output_type = ""

    def emit_udf_str(self, col_a: str, col_b: str) -> str:
        return (
            "F.udf("
            "lambda x, y: y if x is None else (x if y is None else (x if x >= y else y)), "
            "IntegerType()"
            f")({col_a}, {col_b})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str) -> str:
        return f"F.greatest({col_a}, {col_b})"