class StringFindInSetCommaIndex(SimplePairedExpr):
    col_types   = ["string", "string"]
    is_bool     = False
    output_type = "int"

    def emit_pyspark_str(self, col_a: str, col_b: str) -> str:
        return f"F.find_in_set({col_a}, {col_b})"

    def emit_udf_str(self, col_a: str, col_b: str) -> str:
        return (
            "F.udf("
            "lambda x, y: None if x is None or y is None else "
            "(0 if ',' in x else "
            "(y.split(',').index(x) + 1 if x in y.split(',') else 0)), "
            "IntegerType()"
            f")({col_a}, {col_b})"
        )