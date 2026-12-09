class StringConcatWsDashNullSkipping(SimplePairedExpr):
    col_types   = ["string", "string", "string"]
    is_bool     = False
    output_type = ""

    def emit_pyspark_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return f"F.concat_ws('-', {col_a}, {col_b}, {col_c})"

    def emit_udf_str(self, col_a: str, col_b: str, col_c: str) -> str:
        return (
            "F.udf(lambda x, y, z: '-'.join([v for v in (x, y, z) "
            f"if v is not None]), StringType())({col_a}, {col_b}, {col_c})"
        )