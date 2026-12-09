class IntNullSafeEquality(SimplePairedExpr):
    col_types   = ["int", "int"]
    is_bool     = True
    output_type = ""

    def emit_pyspark_str(self, col_a: str, col_b: str) -> str:
        return f"F.equal_null({col_a}, {col_b})"

    def emit_udf_str(self, col_a: str, col_b: str) -> str:
        return (
            "F.udf("
            "lambda x, y: True if x is None and y is None else "
            "(False if x is None or y is None else x == y), "
            f"BooleanType())({col_a}, {col_b})"
        )