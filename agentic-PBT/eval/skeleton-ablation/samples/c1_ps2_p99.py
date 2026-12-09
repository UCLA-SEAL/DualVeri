class StringArrayInsertMiddleJoinNullReplacement(SimplePairedExpr):
    col_types = ["string", "string", "string"]
    is_bool = False
    output_type = "string"

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            "F.udf("
            "lambda x, y, z: "
            "('<NULL>' if x is None else x) + '|' + "
            "('<NULL>' if y is None else y) + '|' + "
            "('<NULL>' if z is None else z), "
            "StringType()"
            f")({col_a}, {col_b}, {col_c})"
        )

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            f"F.array_join("
            f"F.array_insert(F.array({col_a}, {col_c}), F.lit(2), {col_b}), "
            f"'|', "
            f"'<NULL>'"
            f")"
        )